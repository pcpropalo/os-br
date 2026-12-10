#!/usr/bin/env python3
# os-br — fb2/epub book reader v26.12-alpha
# https://github.com/pcpropalo/os-br
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 pcpropalo
# Developed with AI tools
# deps: gtk3 pango python-cairo python-gobject gdk-pixbuf2
# Usage: ./os-br.py /path/book.fb2 (/path/book.fb2.zip /path/book.epub)


import gi
import os
import re
import sys
import json
import math
import time
import bisect
import base64
import zipfile
import posixpath
import xml.etree.ElementTree as ET
gi.require_version('Gtk', '3.0')
gi.require_version('PangoCairo', '1.0')
from gi.repository import Gtk, Gdk, GdkPixbuf, GLib, Pango, PangoCairo

# === Interface settings (edited manually) ===
BOOK_FONT = 18              # book font size at scale 1.0, px
FONT_SCALE = 1.0            # initial book scale
FONT_SCALE_MIN = 0.9       
FONT_SCALE_MAX = 2.0
BOOK_MARGIN = 30            # book text margins, px
WINDOW_RATIO = (0.6, 0.85)  # reading window — fractions of the screen: width, height
NOTE_WIDTH = 680            # footnote window, px (no wider than half the screen)
NOTE_FONT = 16              # footnote font size, px
NOTE_PADDING = 20           # footnote horizontal padding, px
NOTE_PADDING_V = 10         # vertical, px
BOOKMARK_WIDTH = 600        # bookmarks window, px (no wider than 45% of the screen)
BOOKMARK_FONT = 16          # bookmark quote font size, px
BOOKMARK_INFO_FONT = 13     # bookmark caption font size, px
DIALOG_HEIGHT = 0.5         # height cap for the footnote and bookmarks windows — fraction of the screen
DIALOG_MIN_HEIGHT = 100     # their initial height, px
WINDOW_FRAME = 40           # reserve for the window title bar, px
TOAST_FONT = 13             # toast font size, px
TOAST_TIMEOUT = 2000        # toast display time, ms
IMAGE_RATIO = 0.8           # image window — fraction of the screen
TOC_WIDTH = 500             # table-of-contents window, px
TOC_HEIGHT = 600
SWIPE = 50                  # swipe threshold, px
TOUCH_DOUBLE = 0.35         # double tap: interval between touches, s
SNIPPET_LENGTH = 160         # bookmark quote length, characters

# === Parsing books into blocks ===
# Block: {'type', 'markup', 'anchor'?, 'links'?, 'image'?, 'alt'?}
# type: title subtitle p epigraph cite poem attribution gap break image
# markup — text with inline Pango markup (<i> <b> <s> <sub> <sup>)
# links — [{'start','end','target'}] in the visible text coordinates of the block

XLINK_HREF = '{http://www.w3.org/1999/xlink}href'
FB2_INLINE = {'emphasis': 'i', 'strong': 'b', 'strikethrough': 's', 'sub': 'sub', 'sup': 'sup'}
HTML_INLINE = {'em': 'i', 'i': 'i', 'strong': 'b', 'b': 'b', 'strike': 's', 's': 's',
               'sub': 'sub', 'sup': 'sup', 'u': 'u'}
HTML_HEAD = {'h1', 'h2', 'h3', 'h4', 'h5', 'h6'}
HTML_BLOCK = {'p', 'div', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'li', 'ul', 'ol', 'blockquote',
              'pre', 'center', 'section', 'article', 'table', 'tr', 'td', 'th', 'figure',
              'figcaption', 'dd', 'dt'}
FB2_NOTE_BODIES = ('notes', 'comments')

def tag_of(elem):
    return elem.tag.split('}')[-1] if '}' in elem.tag else elem.tag

def esc(text):
    return text.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')

def squeeze(text):
    return re.sub(r'\s+', ' ', text)

def plain_of(markup):
    return re.sub(r'<[^>]+>', '', markup)

def visible_of(markup):
    text = re.sub(r'<[^>]+>', '', markup)
    return text.replace('&lt;', '<').replace('&gt;', '>').replace('&amp;', '&')

def inline_markup(elem, styles, links, base, href_attr):
    parts = []
    plain = 0
    if elem.text:
        text = squeeze(elem.text)
        parts.append(esc(text))
        plain += len(text)
    for child in elem:
        t = tag_of(child)
        if t in styles:
            inner, n = inline_markup(child, styles, links, base + plain, href_attr)
            wrap = styles[t]
            parts.append(f'<{wrap}>{inner}</{wrap}>')
            plain += n
        elif t == 'a':
            start = base + plain
            inner, n = inline_markup(child, styles, links, start, href_attr)
            parts.append(inner)
            plain += n
            href = child.get(href_attr) or child.get(XLINK_HREF)
            if href and n:
                links.append({'start': start, 'end': start + n, 'target': href})
        elif t == 'br':
            parts.append(' ')
        elif t in ('image', 'img'):
            pass
        else:
            inner, n = inline_markup(child, styles, links, base + plain, href_attr)
            parts.append(inner)
            plain += n
        if child.tail:
            tail = squeeze(child.tail)
            parts.append(esc(tail))
            plain += len(tail)
    return ''.join(parts), plain

def finish_block(kind, parts, links, blocks, anchor=None):
    markup = ''.join(parts)
    lead = len(markup) - len(markup.lstrip())
    markup = markup.strip()
    if not markup:
        return None
    block = {'type': kind, 'markup': markup}
    if anchor:
        block['anchor'] = anchor
    if links:
        for link in links:
            link['start'] -= lead
            link['end'] -= lead
        block['links'] = links
    blocks.append(block)
    return block

def block_from_inline(elem, kind, blocks):
    links = []
    markup, _ = inline_markup(elem, FB2_INLINE, links, 0, XLINK_HREF)
    return finish_block(kind, [markup], links, blocks, elem.get('id'))

# --- FB2 ---

def fb2_title(elem):
    parts = []
    text = squeeze(elem.text or '').strip()
    if text:
        parts.append(esc(text))
    for child in elem:
        markup, _ = inline_markup(child, FB2_INLINE, [], 0, XLINK_HREF)
        if markup.strip():
            parts.append(markup.strip())
        tail = squeeze(child.tail or '').strip()
        if tail:
            parts.append(esc(tail))
    return ' ● '.join(parts)

def fb2_quote(elem, kind, blocks):
    for child in elem:
        t = tag_of(child)
        if t == 'p':
            block_from_inline(child, kind, blocks)
        elif t == 'text-author':
            block_from_inline(child, 'attribution', blocks)
        elif t == 'empty-line':
            blocks.append({'type': 'gap'})
        else:
            fb2_quote(child, kind, blocks)

def fb2_poem(elem, blocks):
    for child in elem:
        t = tag_of(child)
        if t == 'stanza':
            lines = []
            for verse in child:
                if tag_of(verse) != 'v':
                    continue
                markup, _ = inline_markup(verse, FB2_INLINE, [], 0, XLINK_HREF)
                if markup.strip():
                    lines.append(markup.strip())
            if lines:
                blocks.append({'type': 'poem', 'markup': '\n'.join(lines)})
        elif t == 'title':
            markup = fb2_title(child)
            if markup:
                blocks.append({'type': 'subtitle', 'markup': markup})
        elif t == 'text-author':
            block_from_inline(child, 'attribution', blocks)
        elif t == 'epigraph':
            fb2_quote(child, 'epigraph', blocks)

def fb2_walk(container, blocks, state, images):
    anchors = state.setdefault('anchors', {})
    for elem in container:
        t = tag_of(elem)
        if t == 'section':
            if blocks:
                blocks.append({'type': 'break'})
            if elem.get('id'):
                anchors[elem.get('id')] = len(blocks)
            fb2_walk(elem, blocks, state, images)
        elif t == 'title':
            markup = fb2_title(elem)
            if markup:
                state['toc'].append({'text': visible_of(markup), 'block': len(blocks)})
                blocks.append({'type': 'title', 'markup': markup, 'anchor': elem.get('id')})
        elif t == 'subtitle':
            block_from_inline(elem, 'subtitle', blocks)
        elif t == 'p':
            block_from_inline(elem, 'p', blocks)
        elif t == 'empty-line':
            blocks.append({'type': 'gap'})
        elif t in ('epigraph', 'cite'):
            fb2_quote(elem, t, blocks)
        elif t == 'poem':
            fb2_poem(elem, blocks)
        elif t == 'image':
            ref = (elem.get(XLINK_HREF) or '').lstrip('#')
            block = {'type': 'image', 'image': images.get(ref), 'alt': ref}
            if elem.get('id'):
                block['anchor'] = elem.get('id')
            blocks.append(block)
        else:
            fb2_walk(elem, blocks, state, images)

def fb2_meta(root):
    meta = {'title': '', 'author': ''}
    for elem in root.iter():
        t = tag_of(elem)
        if t == 'book-title' and not meta['title']:
            meta['title'] = squeeze(elem.text or '').strip()
        elif t == 'author' and not meta['author']:
            name = []
            for part in elem:
                if tag_of(part) in ('first-name', 'middle-name', 'last-name', 'nickname'):
                    name.append(squeeze(part.text or '').strip())
            meta['author'] = ' '.join(n for n in name if n)
    return meta

def fb2_cover(root, images):
    for elem in root.iter():
        if tag_of(elem) == 'coverpage':
            for img in elem.iter():
                if tag_of(img) == 'image':
                    ref = (img.get(XLINK_HREF) or '').lstrip('#')
                    return images.get(ref)
    return None

def collect_notes(container, notes, images):
    for elem in container:
        if tag_of(elem) == 'section' and elem.get('id'):
            sec_blocks = []
            fb2_walk(elem, sec_blocks, {'toc': []}, images)
            if sec_blocks:
                notes[elem.get('id')] = sec_blocks
        else:
            collect_notes(elem, notes, images)

def parse_fb2(data):
    root = ET.fromstring(data)
    images = {}
    for elem in root.iter():
        if tag_of(elem) == 'binary' and elem.get('id'):
            try:
                images[elem.get('id')] = base64.b64decode(elem.text or '')
            except Exception:
                pass
    main = None
    note_bodies = []
    for elem in root:
        if tag_of(elem) != 'body':
            continue
        if (elem.get('name') or '').lower() in FB2_NOTE_BODIES:
            note_bodies.append(elem)
        elif main is None:
            main = elem
    state = {'toc': []}
    blocks = []
    if main is not None:
        fb2_walk(main, blocks, state, images)
    anchors = state.get('anchors', {})
    notes = {}
    for body in note_bodies:
        collect_notes(body, notes, images)
    for index, block in enumerate(blocks):
        if block.get('anchor'):
            anchors.setdefault(block['anchor'], index)
        for link in block.get('links', []):
            ref = (link['target'] or '').lstrip('#')
            if ref in notes:
                link['note'] = notes[ref]
            elif ref in anchors:
                link['block'] = anchors[ref]
    return {'blocks': blocks, 'toc': state['toc'], 'notes': notes,
            'meta': fb2_meta(root), 'cover': fb2_cover(root, images)}

# --- EPUB ---

def html_image(elem, blocks, ctx):
    src = (elem.get('src') or '').split('#')[0]
    alt = elem.get('alt') or os.path.basename(src)
    data = None
    if src and not src.startswith(('http:', 'https:', 'data:')):
        path = posixpath.normpath(posixpath.join(ctx['base'], src))
        if path in ctx['names']:
            try:
                data = ctx['zip'].read(path)
            except Exception:
                data = None
    blocks.append({'type': 'image', 'image': data, 'alt': alt})

def html_collect(el, blocks, ctx, kind='p'):
    parts = []
    links = []
    ids = []
    plain = 0

    def add_text(text):
        nonlocal plain
        text = squeeze(text)
        parts.append(esc(text))
        plain += len(text)

    def flush():
        nonlocal parts, links, plain, ids
        block = finish_block(kind, parts, links, blocks, ids[0] if len(ids) == 1 else None)
        if block is not None:
            for name in ids:
                ctx['ids'][name] = len(blocks) - 1
            if kind == 'title':
                ctx['toc'].append({'text': visible_of(block['markup']), 'block': len(blocks) - 1})
        parts = []
        links = []
        plain = 0
        ids = []

    if el.get('id'):
        ids.append(el.get('id'))
    if el.text:
        add_text(el.text)
    for child in el:
        t = tag_of(child)
        cid = child.get('id')
        if t in HTML_BLOCK:
            flush()
            html_collect(child, blocks, ctx, 'title' if t in HTML_HEAD else 'p')
        elif t in ('img', 'image'):
            flush()
            html_image(child, blocks, ctx)
            if cid:
                ctx['ids'][cid] = len(blocks) - 1
        elif t in ('hr',):
            flush()
            blocks.append({'type': 'break'})
            if cid:
                ctx['ids'][cid] = len(blocks) - 1
        elif t == 'br':
            parts.append(' ')
        elif t in HTML_INLINE or t == 'a':
            if cid:
                ids.append(cid)
            start = plain
            inner, n = inline_markup(child, HTML_INLINE, links, start, 'href')
            parts.append(inner)
            plain += n
            if t == 'a':
                href = child.get('href')
                if href and n:
                    links.append({'start': start, 'end': start + n, 'target': href})
        else:
            if cid:
                ids.append(cid)
            inner, n = inline_markup(child, HTML_INLINE, links, plain, 'href')
            parts.append(inner)
            plain += n
        if child.tail:
            add_text(child.tail)
    flush()

def epub_resolve(src, ctx):
    path, _, frag = (src or '').partition('#')
    path = posixpath.normpath(posixpath.join(ctx['opf_dir'], path))
    if frag and frag in ctx['ids']:
        return ctx['ids'][frag]
    return ctx['files'].get(path)

def epub_navpoint(np, toc, ctx, level):
    label = ''
    src = ''
    for child in np:
        t = tag_of(child)
        if t == 'navLabel':
            for x in child.iter():
                if tag_of(x) == 'text':
                    label = squeeze(x.text or '').strip()
                    break
        elif t == 'content':
            src = child.get('src') or ''
    if label:
        toc.append({'text': '  ' * level + label, 'block': epub_resolve(src, ctx) or 0})
    for child in np:
        if tag_of(child) == 'navPoint':
            epub_navpoint(child, toc, ctx, level + 1)

def epub_nav_list(nav_el, toc, ctx, level):
    for child in nav_el:
        t = tag_of(child)
        if t == 'ol':
            for li in child:
                if tag_of(li) != 'li':
                    continue
                a = next((x for x in li if tag_of(x) == 'a'), None)
                if a is not None:
                    label = squeeze(''.join(a.itertext())).strip()
                    if label:
                        toc.append({'text': '  ' * level + label,
                                    'block': epub_resolve(a.get('href'), ctx) or 0})
                epub_nav_list(li, toc, ctx, level + 1)

def epub_toc(opf, ctx):
    nav = None
    ncx = None
    for el in opf.iter():
        if tag_of(el) != 'item':
            continue
        if 'nav' in (el.get('properties') or '').split() and nav is None:
            nav = el
        if el.get('media-type') == 'application/x-dtbncx+xml' and ncx is None:
            ncx = el
    toc = []
    if nav is not None:
        path = posixpath.normpath(posixpath.join(ctx['opf_dir'], (nav.get('href') or '').split('#')[0]))
        if path in ctx['names']:
            root = ET.fromstring(ctx['zip'].read(path))
            for el in root.iter():
                if tag_of(el) == 'nav':
                    epub_nav_list(el, toc, ctx, 0)
                    break
    if not toc and ncx is not None:
        path = posixpath.normpath(posixpath.join(ctx['opf_dir'], (ncx.get('href') or '').split('#')[0]))
        if path in ctx['names']:
            root = ET.fromstring(ctx['zip'].read(path))
            for el in root.iter():
                if tag_of(el) == 'navMap':
                    for np in el:
                        if tag_of(np) == 'navPoint':
                            epub_navpoint(np, toc, ctx, 0)
                    break
    return toc

def epub_meta(opf):
    meta = {'title': '', 'author': ''}
    cover_id = None
    for el in opf.iter():
        t = tag_of(el)
        if t == 'title' and not meta['title']:
            meta['title'] = squeeze(''.join(el.itertext())).strip()
        elif t == 'creator' and not meta['author']:
            meta['author'] = squeeze(''.join(el.itertext())).strip()
        elif t == 'meta' and el.get('name') == 'cover':
            cover_id = el.get('content')
    return meta, cover_id

def epub_cover(opf, ctx, cover_id):
    for el in opf.iter():
        if tag_of(el) != 'item':
            continue
        props = (el.get('properties') or '').split()
        if (cover_id and el.get('id') == cover_id) or 'cover-image' in props:
            path = posixpath.normpath(posixpath.join(ctx['opf_dir'], (el.get('href') or '').split('#')[0]))
            if path in ctx['names']:
                return ctx['zip'].read(path)
    return None

def parse_epub(path):
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        nameset = set(names)
        try:
            container = ET.fromstring(z.read('META-INF/container.xml'))
        except KeyError:
            raise ValueError('Invalid EPUB format: container.xml is missing')
        opf_path = ''
        for el in container.iter():
            if tag_of(el) == 'rootfile':
                opf_path = el.get('full-path') or ''
                break
        if not opf_path or opf_path not in nameset:
            raise ValueError('Invalid EPUB format: OPF file not found')
        opf = ET.fromstring(z.read(opf_path))
        ctx = {'zip': z, 'names': nameset, 'opf_dir': posixpath.dirname(opf_path),
               'ids': {}, 'files': {}, 'toc': []}
        items = {}
        spine = []
        for el in opf.iter():
            t = tag_of(el)
            if t == 'item' and el.get('id'):
                items[el.get('id')] = el
            elif t == 'itemref':
                spine.append(el.get('idref'))
        blocks = []
        for idref in spine:
            item = items.get(idref)
            if item is None:
                continue
            href = (item.get('href') or '').split('#')[0]
            path_in_zip = posixpath.normpath(posixpath.join(ctx['opf_dir'], href))
            if path_in_zip not in nameset:
                continue
            root = ET.fromstring(z.read(path_in_zip))
            body = None
            for el in root.iter():
                if tag_of(el) == 'body':
                    body = el
                    break
            if body is None:
                body = root
            ctx['base'] = posixpath.dirname(path_in_zip)
            ctx['files'][path_in_zip] = len(blocks)
            html_collect(body, blocks, ctx, 'p')
        for block in blocks:
            for link in block.get('links', []):
                index = epub_resolve(link['target'], ctx)
                if index is not None:
                    link['block'] = index
        toc = epub_toc(opf, ctx)
        if not toc or len(toc) < len(ctx['toc']) / 2:
            toc = ctx['toc'] or toc
        meta, cover_id = epub_meta(opf)
        cover = epub_cover(opf, ctx, cover_id)
    return {'blocks': blocks, 'toc': toc, 'notes': [], 'meta': meta, 'cover': cover}

def read_book(path):
    base = os.path.basename(path).lower()
    ext = os.path.splitext(path)[1].lower()
    if ext == '.epub':
        return parse_epub(path)
    if ext == '.fb2':
        with open(path, 'rb') as f:
            return parse_fb2(f.read())
    with open(path, 'rb') as f:
        head = f.read(4)
    if head == b'PK\x03\x04':
        with zipfile.ZipFile(path) as z:
            name = next((n for n in z.namelist() if n.lower().endswith('.fb2')), None)
            if name is None:
                raise ValueError('No .fb2 file found in the archive')
            return parse_fb2(z.read(name))
    raise ValueError(f'Unsupported file format: {base}')

# === Reading state next to the script ===

CONFIG_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'os-br_config.json')

def load_config():
    try:
        with open(CONFIG_PATH, encoding='utf-8') as f:
            return json.load(f)
    except Exception:
        return {}

def save_config(config):
    try:
        with open(CONFIG_PATH, 'w', encoding='utf-8') as f:
            json.dump(config, f, ensure_ascii=False, indent=2)
    except Exception:
        pass

class BookReader:
    def __init__(self):
        self.app = Gtk.Application()
        self.app.connect("activate", self.on_activate)
        self.config = load_config()
        self.default_font_scale = FONT_SCALE
        self.font_scale = min(max(self.config.get('font_scale', self.default_font_scale),
                                  FONT_SCALE_MIN), FONT_SCALE_MAX)
        self.last_dir = self.config.get('last_dir') or None
        self.current_page = 0
        self.total_pages = 0
        self.blocks = []
        self.block_offsets = []
        self.notes = []
        self.meta = {}
        self.cover = None
        self.link_ranges = []
        self.image_count = 0
        self.toc = []
        self.book_path = ''
        self.search_matches = []
        self.search_index = -1
        self.popover = None
        self.bookmarks = self.config.get('bookmarks')
        if not isinstance(self.bookmarks, list):
            self.bookmarks = []
        self.config['bookmarks'] = self.bookmarks

    def on_activate(self, app):
        self.window = Gtk.ApplicationWindow(application=app, title='os-br')
        self.window.set_icon_name("book")
        self.window.connect('key-press-event', self.on_key_press)
        self.window.connect('destroy', lambda w: self.save_state())
        monitor = Gdk.Display.get_default().get_primary_monitor()
        screen_geometry = monitor.get_geometry()
        self.screen_width = screen_geometry.width
        self.screen_height = screen_geometry.height
        self.initial_width = int(self.screen_width * WINDOW_RATIO[0])
        self.initial_height = int(self.screen_height * WINDOW_RATIO[1])
        self.window.resize(self.initial_width, self.initial_height)
        self.window.set_position(Gtk.WindowPosition.CENTER)
        self.overlay = Gtk.Overlay()
        self.window.add(self.overlay)
        self.text_scrolled = Gtk.ScrolledWindow()
        self.text_scrolled.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        self.text_view = Gtk.TextView()
        self.text_view.set_editable(False)
        self.text_view.set_wrap_mode(Gtk.WrapMode.WORD)
        self.text_view.set_cursor_visible(True)
        self.text_buffer = self.text_view.get_buffer()
        self.build_tags()
        self.css_provider = Gtk.CssProvider()
        self.text_view.get_style_context().add_provider(self.css_provider, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        self.text_scrolled.add(self.text_view)
        self.overlay.add(self.text_scrolled)
        vadjustment = self.text_scrolled.get_vadjustment()
        vadjustment.connect('value-changed', self.on_scroll_changed)
        vadjustment.connect('changed', self.on_adjustment_changed)
        self.apply_font_scale()
        self.text_view.set_left_margin(BOOK_MARGIN)
        self.text_view.set_right_margin(BOOK_MARGIN)
        self.context_menu_visible = False
        self.hotkeys_table = self.hotkeys()
        self.context_menu = self.build_context_menu()
        self.text_view.connect("button-press-event", self.on_textview_button_press)
        self.touch_start_x = 0
        self.touch_start_y = 0
        self.touch_state = 0
        self.touch_last_x = 0
        self.touch_last_y = 0
        self.touch_last_time = 0
        self.touch_swipe_threshold = SWIPE
        self.text_view.connect('touch-event', self.on_touch_event)
        self.text_view.connect("size-allocate", self.on_size_allocate)
        self.window.show_all()
        if len(sys.argv) > 1:
            self.load_book(sys.argv[1])
        elif self.config.get('book') and os.path.exists(self.config['book']):
            self.load_book(self.config['book'])
        else:
            self.open_file_dialog()

    def on_scroll_changed(self, adjustment):
        page_size = adjustment.get_page_size()
        if page_size <= 0:
            return
        self.total_pages = self.page_count(adjustment)
        value = min(adjustment.get_value(), max(adjustment.get_upper() - page_size, 0))
        self.current_page = max(0, min(int(round(value / page_size)), self.total_pages - 1))
        self.update_title()

    def on_adjustment_changed(self, adjustment):
        self.total_pages = self.page_count(adjustment)
        self.update_adjustments()
        self.update_title()

    def open_file_dialog(self):
        dialog = Gtk.FileChooserDialog(
            title="Open book",
            parent=self.window,
            action=Gtk.FileChooserAction.OPEN
        )
        dialog.add_buttons(
            "Cancel", Gtk.ResponseType.CANCEL,
            "Open", Gtk.ResponseType.OK
        )
        if self.last_dir:
            dialog.set_current_folder(self.last_dir)
        filter_ebook = Gtk.FileFilter()
        filter_ebook.set_name("ebook")
        filter_ebook.add_pattern("*.fb2")
        filter_ebook.add_pattern("*.fb2.zip")
        filter_ebook.add_pattern("*.epub")
        dialog.add_filter(filter_ebook)
        response = dialog.run()
        if response == Gtk.ResponseType.OK:
            file_path = dialog.get_filename()
            self.last_dir = os.path.dirname(file_path)
            self.load_book(file_path)
        dialog.destroy()

    def hotkeys(self):
        ctrl = Gdk.ModifierType.CONTROL_MASK
        return (
            ('Open...', 'Ctrl+O', ctrl, (Gdk.KEY_o,), self.open_file_dialog),
            ('Close', 'Ctrl+W', ctrl, (Gdk.KEY_w,), self.on_close),
            None,
            ('Zoom in', 'Ctrl++', ctrl, (Gdk.KEY_plus, Gdk.KEY_equal, Gdk.KEY_KP_Add), self.on_zoom_in),
            ('Zoom out', 'Ctrl+-', ctrl, (Gdk.KEY_minus, Gdk.KEY_KP_Subtract), self.on_zoom_out),
            ('Reset zoom', 'Ctrl+0', ctrl, (Gdk.KEY_0,), self.on_zoom_reset),
            None,
            ('Table of contents', 'Ctrl+T', ctrl, (Gdk.KEY_t,), self.on_toc),
            ('Go to page', 'Ctrl+P', ctrl, (Gdk.KEY_p,), self.on_page),
            ('Find', 'Ctrl+F', ctrl, (Gdk.KEY_f,), self.on_find),
            None,
            ('Copy', 'Ctrl+C', ctrl, (Gdk.KEY_c,), self.on_copy),
            None,
            ('Add bookmark', 'Ctrl+D', ctrl, (Gdk.KEY_d,), self.add_bookmark),
            ('Bookmarks', 'Ctrl+B', ctrl, (Gdk.KEY_b,), self.show_bookmarks),
            None,
            ('Fullscreen', 'Enter', 0, (Gdk.KEY_Return, Gdk.KEY_KP_Enter), self.toggle_fullscreen),
            None,
            ('Quit', 'Ctrl+Q', ctrl, (Gdk.KEY_q,), self.window.destroy),
            # no menu items
            (None, None, 0, (Gdk.KEY_Right, Gdk.KEY_Page_Down, Gdk.KEY_space), self.next_page),
            (None, None, 0, (Gdk.KEY_Left, Gdk.KEY_Page_Up, Gdk.KEY_BackSpace), self.prev_page),
            (None, None, 0, (Gdk.KEY_Down,), self.scroll_down),
            (None, None, 0, (Gdk.KEY_Up,), self.scroll_up),
            (None, None, 0, (Gdk.KEY_Escape,), self.on_escape),
        )

    def build_context_menu(self):
        menu = Gtk.Menu()
        self.menu_items = {}
        menu.connect("hide", lambda w: setattr(self, 'context_menu_visible', False))
        for item in self.hotkeys_table:
            if item is None:
                menu.append(Gtk.SeparatorMenuItem())
                continue
            label_text, accelerator_text = item[0], item[1]
            if label_text is None:
                continue
            menu_item = Gtk.MenuItem()
            box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=50)
            box.pack_start(Gtk.Label(label=label_text, xalign=0), True, True, 0)
            box.pack_start(Gtk.Label(label=accelerator_text, xalign=1), False, False, 0)
            menu_item.add(box)
            menu_item.connect("activate", lambda w, action=item[4]: action())
            self.menu_items[label_text] = menu_item
            menu.append(menu_item)
        menu.show_all()
        return menu

    def on_textview_button_press(self, widget, event):
        if event.type == Gdk.EventType.TRIPLE_BUTTON_PRESS:
            return True
        if event.type == Gdk.EventType.DOUBLE_BUTTON_PRESS and event.button == Gdk.BUTTON_PRIMARY:
            self.close_popover()
            self.toggle_fullscreen()
            return True
        if event.button == Gdk.BUTTON_SECONDARY:
            item = self.menu_items.get('Copy')
            if item is not None:
                item.set_sensitive(len(self.text_buffer.get_selection_bounds()) == 2)
            self.context_menu_visible = True
            self.context_menu.popup_at_pointer(event)
            return True
        if event.button == Gdk.BUTTON_PRIMARY:
            self.close_popover()
            if self.open_link_at(event.x, event.y):
                return True

    def on_copy(self):
        bounds = self.text_buffer.get_selection_bounds()
        if len(bounds) != 2:
            return
        text = self.text_buffer.get_text(bounds[0], bounds[1], False)
        Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD).set_text(text, -1)
        self.toast(f'Characters copied: {len(text)}')

    def link_at_offset(self, offset):
        for entry in self.link_ranges:
            if entry[0] <= offset < entry[1]:
                return entry
        return None

    def link_at_position(self, x, y):
        bx, by = self.text_view.window_to_buffer_coords(Gtk.TextWindowType.WIDGET, int(x), int(y))
        offset = self.text_view.get_iter_at_position(bx, by)[1].get_offset()
        return self.link_at_offset(offset)

    def open_link_at(self, x, y):
        entry = self.link_at_position(x, y)
        if entry is None:
            return False
        self.open_link(entry)
        return True

    def open_link(self, entry):
        if entry[2] == 'image':
            self.show_image(entry[3])
        elif entry[2] == 'note':
            self.show_note(entry[3])
        elif entry[2] == 'block':
            self.jump_to_block(entry[3])

    def jump_to_block(self, index):
        if not 0 <= index < len(self.block_offsets):
            return
        it = self.text_buffer.get_iter_at_offset(self.block_offsets[index])
        self.text_buffer.place_cursor(it)
        self.text_view.scroll_to_iter(it, 0.05, False, 0, 0)

    def render_note(self, buffer, blocks):
        for block in blocks:
            if block['type'] in ('break', 'gap'):
                buffer.insert(buffer.get_end_iter(), '\n')
            elif block['type'] != 'image':
                self.insert_block(buffer, block)

    def set_font_px(self, widget, selector, size):
        provider = Gtk.CssProvider()
        provider.load_from_data(f'{selector} {{ font-size: {size}px; }}'.encode())
        widget.get_style_context().add_provider(provider, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)

    def fit_note_window(self, window, view, width):
        try:
            y, height = view.get_line_yrange(view.get_buffer().get_end_iter())
        except Exception:
            return False
        if window.get_visible():
            cap = int((getattr(self, 'screen_height', 0) or 800) * DIALOG_HEIGHT)
            window.resize(width, max(DIALOG_MIN_HEIGHT, min(y + height + WINDOW_FRAME, cap)))
        return False

    def show_note(self, blocks):
        self.close_popover()
        buffer = Gtk.TextBuffer()
        self.build_tags(buffer)
        self.render_note(buffer, blocks)
        view = Gtk.TextView()
        view.set_buffer(buffer)
        view.set_editable(False)
        view.set_cursor_visible(False)
        view.set_wrap_mode(Gtk.WrapMode.WORD)
        view.set_left_margin(NOTE_PADDING)
        view.set_right_margin(NOTE_PADDING)
        view.set_top_margin(NOTE_PADDING_V)
        view.set_bottom_margin(NOTE_PADDING_V)
        self.set_font_px(view, 'textview', NOTE_FONT)
        scrolled = Gtk.ScrolledWindow()
        scrolled.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        scrolled.add(view)
        width = min(NOTE_WIDTH, int((getattr(self, 'screen_width', 0) or 1280) * 0.5))
        self.popover = Gtk.Window(transient_for=self.window, title='Footnote',
                                  window_position=Gtk.WindowPosition.CENTER_ON_PARENT,
                                  resizable=True)
        self.popover.set_default_size(width, DIALOG_MIN_HEIGHT)
        self.popover.add(scrolled)
        self.popover.connect('button-press-event', lambda w, e: self.close_popover())
        self.popover.connect('key-press-event', self.on_image_key)
        self.popover.show_all()
        self.popover.present()
        GLib.idle_add(self.fit_note_window, self.popover, view, width)

    def decode_image(self, data):
        if not data:
            return None
        loader = GdkPixbuf.PixbufLoader()
        try:
            loader.write(data)
            loader.close()
            return loader.get_pixbuf()
        except Exception:
            return None

    def show_image(self, index):
        if not 0 <= index < len(self.blocks):
            return
        pixbuf = self.decode_image(self.blocks[index].get('image'))
        if pixbuf is None:
            return
        self.close_popover()
        title = f"Image: {self.blocks[index].get('alt') or 'untitled'}"
        self.popover = Gtk.Window(transient_for=self.window, title=title,
                                  window_position=Gtk.WindowPosition.CENTER_ON_PARENT)
        screen_w = getattr(self, 'screen_width', 0) or 1280
        screen_h = getattr(self, 'screen_height', 0) or 800
        self.popover.set_default_size(min(pixbuf.get_width() + 24, int(screen_w * IMAGE_RATIO)),
                                      min(pixbuf.get_height() + 24, int(screen_h * IMAGE_RATIO)))
        scrolled = Gtk.ScrolledWindow()
        scrolled.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        scrolled.add(Gtk.Image.new_from_pixbuf(pixbuf))
        self.popover.add(scrolled)
        self.popover.connect('button-press-event', lambda w, e: self.close_popover())
        self.popover.connect('key-press-event', self.on_image_key)
        self.popover.show_all()
        self.popover.present()

    def on_image_key(self, widget, event):
        if event.keyval == Gdk.KEY_Escape:
            self.close_popover()
            return True
        return False

    def load_book(self, path):
        path = os.path.abspath(path)
        if not os.path.exists(path):
            self.text_buffer.set_text(f"File not found: {path}")
            return False
        try:
            book = read_book(path)
        except Exception as e:
            self.text_buffer.set_text(f"Error reading book: {str(e)}")
            return False
        fraction = self.config.get('fraction', 0) if self.config.get('book') == path else 0
        self.config['book'] = path
        self.book_path = path
        self.meta = book['meta']
        self.cover = book['cover']
        self.notes = book['notes']
        meta = self.meta_blocks(book)
        self.blocks = meta + book['blocks']
        self.toc = [dict(t, block=t['block'] + len(meta)) if 'block' in t else t for t in book['toc']]
        self.window.set_title(f"os-br - {os.path.basename(path)}")
        self.reset_search()
        self.render_blocks()
        self.update_adjustments()
        self.on_scroll_changed(self.text_scrolled.get_vadjustment())
        if fraction > 0:
            GLib.idle_add(self.restore_fraction, fraction)
        return True

    def meta_blocks(self, book):
        blocks = []
        if book['meta'].get('title'):
            blocks.append({'type': 'title', 'markup': esc(book['meta']['title'])})
        if book['meta'].get('author'):
            blocks.append({'type': 'subtitle', 'markup': esc(book['meta']['author'])})
        if book['cover']:
            blocks.append({'type': 'image', 'image': book['cover'], 'alt': 'cover'})
        if blocks:
            blocks.append({'type': 'gap'})
        return blocks

    def build_tags(self, buffer=None):
        buffer = self.text_buffer if buffer is None else buffer
        buffer.create_tag('title', weight=int(Pango.Weight.BOLD), justification=Gtk.Justification.CENTER,
                          scale=1.4, pixels_above_lines=16, pixels_below_lines=8)
        buffer.create_tag('subtitle', weight=int(Pango.Weight.BOLD), justification=Gtk.Justification.CENTER,
                          scale=1.15, pixels_above_lines=10, pixels_below_lines=4)
        buffer.create_tag('p', indent=28, pixels_below_lines=2)
        buffer.create_tag('epigraph', style=Pango.Style.ITALIC,
                          left_margin=48, right_margin=48, pixels_below_lines=2)
        buffer.create_tag('cite', style=Pango.Style.ITALIC,
                          left_margin=48, right_margin=48, pixels_below_lines=2)
        buffer.create_tag('poem', left_margin=64, pixels_below_lines=2)
        buffer.create_tag('attribution', style=Pango.Style.ITALIC,
                          justification=Gtk.Justification.RIGHT, scale=0.95)
        buffer.create_tag('image', justification=Gtk.Justification.CENTER,
                          pixels_above_lines=6, pixels_below_lines=6)
        buffer.create_tag('link', style=Pango.Style.ITALIC)
        buffer.create_tag('bookmark', background='#ffd54f')
        buffer.create_tag('gap', pixels_above_lines=8)
        buffer.create_tag('break', pixels_above_lines=10)
        buffer.create_tag('search', background='#ffd54f')
        buffer.create_tag('search-current', background='#ff9800')

    def render_blocks(self):
        self.text_buffer.set_text('')
        self.block_offsets = []
        self.link_ranges = []
        self.image_count = 0
        for index, block in enumerate(self.blocks):
            kind = block['type']
            self.block_offsets.append(self.text_buffer.get_end_iter().get_offset())
            if kind in ('break', 'gap'):
                self.text_buffer.insert(self.text_buffer.get_end_iter(), '\n')
                continue
            if kind == 'image':
                self.render_image(block, index)
                continue
            start_offset = self.insert_block(self.text_buffer, block)
            self.render_links(block, start_offset)

    def insert_block(self, buffer, block):
        start_offset = buffer.get_end_iter().get_offset()
        plain = visible_of(block['markup'])
        buffer.insert_markup(buffer.get_end_iter(), block['markup'], -1)
        if buffer.get_end_iter().get_offset() - start_offset != len(plain):
            buffer.delete(buffer.get_iter_at_offset(start_offset), buffer.get_end_iter())
            buffer.insert(buffer.get_end_iter(), plain)
        buffer.insert(buffer.get_end_iter(), '\n')
        buffer.apply_tag_by_name(block['type'], buffer.get_iter_at_offset(start_offset),
                                 buffer.get_end_iter())
        return start_offset

    def render_links(self, block, block_start):
        for link in block.get('links', []):
            if link['end'] <= link['start']:
                continue
            if 'note' in link:
                kind, value = 'note', link['note']
            elif 'block' in link:
                kind, value = 'block', link['block']
            else:
                continue
            start = block_start + link['start']
            end = block_start + link['end']
            self.text_buffer.apply_tag_by_name('link', self.text_buffer.get_iter_at_offset(start),
                                               self.text_buffer.get_iter_at_offset(end))
            self.link_ranges.append((start, end, kind, value))

    def render_image(self, block, index):
        self.image_count += 1
        start_offset = self.text_buffer.get_end_iter().get_offset()
        self.text_buffer.insert(self.text_buffer.get_end_iter(), f"image_{self.image_count}")
        end_offset = self.text_buffer.get_end_iter().get_offset()
        self.text_buffer.insert(self.text_buffer.get_end_iter(), '\n')
        self.text_buffer.apply_tag_by_name('image', self.text_buffer.get_iter_at_offset(start_offset),
                                           self.text_buffer.get_end_iter())
        self.text_buffer.apply_tag_by_name('link', self.text_buffer.get_iter_at_offset(start_offset),
                                           self.text_buffer.get_iter_at_offset(end_offset))
        self.link_ranges.append((start_offset, end_offset, 'image', index))

    def page_count(self, adjustment):
        page_size = adjustment.get_page_size()
        if page_size <= 0:
            return 0
        return max(1, int((adjustment.get_upper() - page_size) // page_size) + 1)

    def go_to_page(self, page_num):
        vadj = self.text_scrolled.get_vadjustment()
        page_size = vadj.get_page_size()
        total = self.page_count(vadj)
        if page_size <= 0 or total == 0:
            return
        page_num = max(0, min(page_num, total - 1))
        vadj.set_value(page_num * page_size)

    def update_title(self):
        if not self.book_path:
            self.window.set_title('os-br')
            return
        if self.total_pages > 0:
            percent = int(round(self.current_page * 100 / max(self.total_pages - 1, 1)))
            title = f"os-br - {self.current_page+1}/{self.total_pages} {percent}%"
        else:
            title = "os-br"
        title += f" - {os.path.basename(self.book_path)}"
        self.window.set_title(title)

    def apply_font_scale(self):
        css = f"textview {{ font-size: {int(BOOK_FONT * self.font_scale)}px; }}"
        self.css_provider.load_from_data(css.encode())
        self.update_adjustments()

    def save_state(self):
        self.config['fraction'] = self.scroll_fraction()
        self.config['font_scale'] = self.font_scale
        if self.last_dir:
            self.config['last_dir'] = self.last_dir
        save_config(self.config)

    def on_close(self):
        self.save_state()
        self.reset_search()
        self.text_buffer.set_text("")
        self.book_path = ''
        self.blocks = []
        self.block_offsets = []
        self.notes = []
        self.meta = {}
        self.cover = None
        self.link_ranges = []
        self.image_count = 0
        self.toc = []
        self.current_page = 0
        self.total_pages = 0
        self.update_title()

    def reset_search(self):
        self.close_popover()
        self.clear_search_highlight()
        self.search_matches = []
        self.search_index = -1

    def scroll_fraction(self):
        vadj = self.text_scrolled.get_vadjustment()
        span = vadj.get_upper() - vadj.get_page_size()
        return vadj.get_value() / span if span > 0 else 0

    def restore_fraction(self, fraction):
        vadj = self.text_scrolled.get_vadjustment()
        span = vadj.get_upper() - vadj.get_page_size()
        vadj.set_value(fraction * span)
        return False

    def set_font_scale(self, scale):
        fraction = self.scroll_fraction()
        self.font_scale = max(FONT_SCALE_MIN, min(FONT_SCALE_MAX, scale))
        self.apply_font_scale()
        GLib.idle_add(self.restore_fraction, fraction)

    def on_zoom_in(self):
        self.set_font_scale(self.font_scale + 0.1)

    def on_zoom_out(self):
        self.set_font_scale(self.font_scale - 0.1)

    def on_zoom_reset(self):
        self.set_font_scale(self.default_font_scale)

    def toggle_fullscreen(self):
        if self.window.get_window().get_state() & Gdk.WindowState.FULLSCREEN:
            self.window.unfullscreen()
        else:
            self.window.fullscreen()

    def on_find(self):
        self.close_popover()
        self.popover = Gtk.Window(
            transient_for=self.window,
            modal=True,
            title="Find",
            window_position=Gtk.WindowPosition.CENTER_ON_PARENT,
            resizable=False,
            deletable=True
        )
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=5)
        box.set_margin_top(10)
        box.set_margin_bottom(10)
        box.set_margin_start(10)
        box.set_margin_end(10)
        self.find_entry = Gtk.SearchEntry()
        self.find_entry.set_placeholder_text("Enter text to search...")
        self.find_entry.connect("search-changed", self.on_search_changed)
        self.find_entry.connect("activate", lambda entry: self.search_next())
        self.find_entry.connect("key-press-event", self.on_find_key)
        self.find_entry.connect("stop-search", lambda entry: self.close_popover())
        box.pack_start(self.find_entry, False, False, 0)
        buttons_box = Gtk.Box(spacing=5)
        prev_btn = Gtk.Button.new_with_label("← Previous")
        prev_btn.connect("clicked", lambda b: self.search_prev())
        buttons_box.pack_start(prev_btn, True, True, 0)
        self.find_label = Gtk.Label(label='')
        buttons_box.pack_start(self.find_label, False, False, 0)
        next_btn = Gtk.Button.new_with_label("Next →")
        next_btn.connect("clicked", lambda b: self.search_next())
        buttons_box.pack_start(next_btn, True, True, 0)
        box.pack_start(buttons_box, False, False, 0)
        self.popover.add(box)
        self.popover.show_all()
        self.find_entry.grab_focus()
        self.clear_search_highlight()
        self.search_matches = []
        self.search_index = -1
        self.update_search_label()

    def close_popover(self):
        if self.popover:
            self.popover.destroy()
            self.popover = None

    def on_find_key(self, entry, event):
        if event.keyval in (Gdk.KEY_Return, Gdk.KEY_KP_Enter) and event.state & Gdk.ModifierType.SHIFT_MASK:
            self.search_prev()
            return True
        return False

    def search_all(self, text):
        matches = []
        if text:
            flags = Gtk.TextSearchFlags.TEXT_ONLY | Gtk.TextSearchFlags.CASE_INSENSITIVE
            it = self.text_buffer.get_start_iter()
            while True:
                found = it.forward_search(text, flags, None)
                if found is None:
                    break
                matches.append((found[0].get_offset(), found[1].get_offset()))
                it = found[1]
        return matches

    def on_search_changed(self, entry):
        origin = self.text_buffer.get_iter_at_mark(self.text_buffer.get_insert()).get_offset()
        self.search_matches = self.search_all(entry.get_text())
        self.search_index = -1
        for i, (start, end) in enumerate(self.search_matches):
            if start >= origin:
                self.search_index = i
                break
        if self.search_index == -1 and self.search_matches:
            self.search_index = 0
        self.show_search_match()

    def show_search_match(self):
        self.clear_search_highlight()
        for start, end in self.search_matches:
            self.text_buffer.apply_tag_by_name('search', self.text_buffer.get_iter_at_offset(start),
                                               self.text_buffer.get_iter_at_offset(end))
        if self.search_index >= 0 and self.search_matches:
            start, end = self.search_matches[self.search_index]
            current = self.text_buffer.get_iter_at_offset(start)
            self.text_buffer.apply_tag_by_name('search-current', current,
                                               self.text_buffer.get_iter_at_offset(end))
            self.text_view.scroll_to_iter(current, 0.1, False, 0, 0)
            self.text_buffer.place_cursor(current)
        self.update_search_label()

    def update_search_label(self):
        if self.search_matches:
            self.find_label.set_text(f'{self.search_index + 1}/{len(self.search_matches)}')
        else:
            self.find_label.set_text('')

    def clear_search_highlight(self):
        for name in ('search', 'search-current'):
            self.text_buffer.remove_tag_by_name(name, self.text_buffer.get_start_iter(),
                                                self.text_buffer.get_end_iter())

    def search_next(self):
        if not self.search_matches:
            return
        self.search_index = (self.search_index + 1) % len(self.search_matches)
        self.show_search_match()

    def search_prev(self):
        if not self.search_matches:
            return
        self.search_index = (self.search_index - 1) % len(self.search_matches)
        self.show_search_match()

    def on_toc(self):
        if not self.toc:
            return
        self.close_popover()
        self.popover = Gtk.Window(
            transient_for=self.window,
            modal=True,
            title="Table of contents",
            window_position=Gtk.WindowPosition.CENTER_ON_PARENT,
            default_width=TOC_WIDTH,
            default_height=TOC_HEIGHT,
            resizable=True,
            deletable=True
        )
        vbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        scrolled = Gtk.ScrolledWindow()
        scrolled.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        listbox = Gtk.ListBox()
        for i, item in enumerate(self.toc):
            label = Gtk.Label(label=item['text'], xalign=0)
            label.set_margin_start(10)
            label.set_margin_end(10)
            label.set_margin_top(5)
            label.set_margin_bottom(5)
            label.set_ellipsize(Pango.EllipsizeMode.END)
            row = Gtk.ListBoxRow()
            row.add(label)
            row.toc_index = i
            listbox.add(row)
        def on_row_activated(listbox, row):
            toc_item = self.toc[row.toc_index]
            offset = self.block_offsets[toc_item['block']] if toc_item['block'] < len(self.block_offsets) else 0
            iter_pos = self.text_buffer.get_iter_at_offset(offset)
            self.text_buffer.place_cursor(iter_pos)
            self.text_view.scroll_to_iter(iter_pos, 0, False, 0, 0)
            self.close_popover()
            self.on_scroll_changed(self.text_scrolled.get_vadjustment())
        listbox.connect("row-activated", on_row_activated)
        scrolled.add(listbox)
        vbox.pack_start(scrolled, True, True, 0)
        self.popover.add(vbox)
        self.popover.show_all()

    def on_page(self):
        if self.total_pages == 0:
            return
        self.close_popover()
        self.popover = Gtk.Window(
            transient_for=self.window,
            modal=True,
            title="Go to page",
            window_position=Gtk.WindowPosition.CENTER_ON_PARENT,
            resizable=False,
            deletable=True
        )
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10)
        box.set_margin_top(15)
        box.set_margin_bottom(15)
        box.set_margin_start(15)
        box.set_margin_end(15)
        label = Gtk.Label(label=f"Enter the page number (1-{self.total_pages}):")
        box.pack_start(label, False, False, 0)
        adj = Gtk.Adjustment(
            value=self.current_page + 1, 
            lower=1, 
            upper=self.total_pages, 
            step_increment=1, 
            page_increment=10
        )
        self.page_spin = Gtk.SpinButton(adjustment=adj)
        self.page_spin.set_numeric(True)
        box.pack_start(self.page_spin, False, False, 0)
        def on_activate(entry):
            page_num = self.page_spin.get_value_as_int() - 1
            if 0 <= page_num < self.total_pages:
                self.go_to_page(page_num)
            self.close_popover()
        self.page_spin.connect("activate", on_activate)
        btn = Gtk.Button.new_with_label("Go")
        btn.connect("clicked", lambda b: on_activate(None))
        box.pack_start(btn, False, False, 0)
        self.popover.add(box)
        self.popover.show_all()
        self.page_spin.grab_focus()

    def page_top_offset(self):
        bx, by = self.text_view.window_to_buffer_coords(Gtk.TextWindowType.WIDGET, 0, 0)
        return self.text_view.get_iter_at_position(bx, by)[1].get_offset()

    def block_index_at(self, offset):
        return max(bisect.bisect_right(self.block_offsets, offset) - 1, 0)

    def snippet_at(self, offset, length=SNIPPET_LENGTH):
        total = self.text_buffer.get_end_iter().get_offset()
        offset = min(max(offset, 0), total)
        first = self.block_index_at(offset)
        best = ''
        for index in range(first, min(first + 6, len(self.block_offsets))):
            start = max(offset, self.block_offsets[index])
            end = self.block_offsets[index + 1] if index + 1 < len(self.block_offsets) else total
            end = min(start + length + 20, end)
            text = self.text_buffer.get_text(self.text_buffer.get_iter_at_offset(start),
                                             self.text_buffer.get_iter_at_offset(end), False)
            text = re.sub(r'^\s*image_\d+\s*', '', ' '.join(text.split()))[:length]
            if len(text) >= 16:
                return text
            best = best or text
        return best

    def add_bookmark(self):
        if not self.book_path:
            return
        offset = self.page_top_offset()
        block = self.block_index_at(offset)
        for bookmark in self.bookmarks:
            if bookmark['book'] == self.book_path and self.block_index_at(bookmark['offset']) == block:
                bookmark.update(offset=offset, fraction=self.scroll_fraction(),
                                text=self.snippet_at(offset), date=time.strftime('%Y-%m-%d %H:%M'))
                save_config(self.config)
                self.toast('Bookmark updated')
                return
        self.bookmarks.append({'book': self.book_path, 'offset': offset,
                               'fraction': self.scroll_fraction(), 'text': self.snippet_at(offset),
                               'date': time.strftime('%Y-%m-%d %H:%M')})
        save_config(self.config)
        self.toast('Bookmark added')

    def bookmark_groups(self):
        groups = {}
        for bookmark in self.bookmarks:
            groups.setdefault(bookmark['book'], []).append(bookmark)
        order = sorted(groups, key=lambda path: (path != self.book_path, os.path.basename(path)))
        return [(path, groups[path]) for path in order]

    def jump_bookmark(self, bookmark):
        if not os.path.exists(bookmark['book']):
            self.toast('Book file not found')
            return
        if bookmark['book'] == self.book_path:
            self.jump_bookmark_now(bookmark)
            return
        dialog = Gtk.MessageDialog(transient_for=self.popover, modal=True,
                                   message_type=Gtk.MessageType.QUESTION,
                                   text=f"Open the book '{os.path.basename(bookmark['book'])}' "
                                        f"and jump to the bookmark?")
        dialog.add_button('Cancel', Gtk.ResponseType.CANCEL)
        dialog.add_button('Open', Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.CANCEL)
        def on_response(dlg, response):
            dlg.destroy()
            if response == Gtk.ResponseType.OK:
                self.jump_bookmark_now(bookmark)
        dialog.connect('response', on_response)
        dialog.show()

    def jump_bookmark_now(self, bookmark):
        if bookmark['book'] != self.book_path and not self.load_book(bookmark['book']):
            return
        self.close_popover()
        self.jump_to_offset(bookmark.get('offset', 0), bookmark.get('text', ''),
                            bookmark.get('fraction', 0))

    def find_matches(self, key):
        matches = []
        flags = Gtk.TextSearchFlags.TEXT_ONLY | Gtk.TextSearchFlags.CASE_INSENSITIVE
        it = self.text_buffer.get_start_iter()
        while True:
            found = it.forward_search(key, flags, None)
            if found is None:
                return matches
            matches.append((found[0].get_offset(), found[1].get_offset()))
            it = found[1]

    def find_phrase(self, phrase, offset):
        for key in (phrase, phrase[:20]):
            if len(key) < 6:
                continue
            matches = self.find_matches(key)
            if matches:
                return min(matches, key=lambda m: abs(m[0] - offset))
        words = phrase.split()
        for anchor, word in enumerate(words):
            if len(word) >= 5:
                break
        else:
            return None
        prefix = len(' '.join(words[:anchor])) + 1
        for start, _ in self.find_matches(word):
            for shift in range(4):
                begin = start - prefix + shift
                if begin < 0:
                    continue
                chunk = ' '.join(self.text_buffer.get_text(
                    self.text_buffer.get_iter_at_offset(begin),
                    self.text_buffer.get_iter_at_offset(begin + len(phrase) + 40), False).split())
                if chunk.startswith(phrase):
                    return begin, begin + len(phrase)
        return None

    def jump_to_offset(self, offset, snippet, fraction):
        start = self.text_buffer.get_start_iter()
        stop = self.text_buffer.get_end_iter()
        self.text_buffer.remove_tag_by_name('bookmark', start, stop)
        phrase = ' '.join(snippet.split())
        found = self.find_phrase(phrase, offset) if phrase else None
        if found is None:
            if 0 <= offset <= stop.get_offset():
                found = (offset, min(offset + 40, stop.get_offset()))
            else:
                self.restore_fraction(fraction)
                return
        it = self.text_buffer.get_iter_at_offset(found[0])
        self.text_buffer.place_cursor(it)
        if found[1] > found[0]:
            self.text_buffer.apply_tag_by_name('bookmark', it,
                                               self.text_buffer.get_iter_at_offset(found[1]))
        self.text_view.scroll_to_iter(it, 0.0, True, 0, 0)
        self.on_scroll_changed(self.text_scrolled.get_vadjustment())

    def delete_bookmark(self, bookmark):
        for i, item in enumerate(self.bookmarks):
            if item is bookmark:
                del self.bookmarks[i]
                break
        save_config(self.config)
        self.fill_bookmarks()
        self.toast('Bookmark deleted')

    def clear_book_bookmarks(self):
        count = sum(1 for bookmark in self.bookmarks if bookmark['book'] == self.book_path)
        if not count:
            return
        dialog = Gtk.MessageDialog(transient_for=self.popover, modal=True,
                                   message_type=Gtk.MessageType.QUESTION,
                                   text=f"Delete all bookmarks of the book "
                                        f"'{os.path.basename(self.book_path)}' ({count})?")
        dialog.add_button('Cancel', Gtk.ResponseType.CANCEL)
        dialog.add_button('Delete', Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.CANCEL)
        def on_response(dlg, response):
            dlg.destroy()
            if response == Gtk.ResponseType.OK:
                self.bookmarks[:] = [b for b in self.bookmarks if b['book'] != self.book_path]
                save_config(self.config)
                self.fill_bookmarks()
                self.toast('Book bookmarks deleted')
        dialog.connect('response', on_response)
        dialog.show()

    def remove_missing_bookmarks(self):
        self.bookmarks[:] = [b for b in self.bookmarks if os.path.exists(b['book'])]
        save_config(self.config)
        self.fill_bookmarks()
        self.toast('Lost bookmarks removed')

    def show_bookmarks(self):
        self.close_popover()
        width = min(BOOKMARK_WIDTH, int((getattr(self, 'screen_width', 0) or 1280) * 0.45))
        self.popover = Gtk.Window(
            transient_for=self.window,
            modal=True,
            title="Bookmarks",
            window_position=Gtk.WindowPosition.CENTER_ON_PARENT,
            default_width=width,
            default_height=DIALOG_MIN_HEIGHT,
            resizable=True,
            deletable=True
        )
        vbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        scrolled = Gtk.ScrolledWindow()
        scrolled.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        scrolled.set_propagate_natural_height(True)
        scrolled.set_max_content_height(int((getattr(self, 'screen_height', 0) or 800) * DIALOG_HEIGHT))
        self.bookmark_list = Gtk.ListBox()
        self.bookmark_list.set_activate_on_single_click(False)
        self.bookmark_list.connect('button-press-event', self.on_bookmark_press)
        scrolled.add(self.bookmark_list)
        vbox.pack_start(scrolled, True, True, 0)
        buttons = Gtk.Box(spacing=5)
        buttons.set_margin_top(5)
        buttons.set_margin_bottom(5)
        buttons.set_margin_start(5)
        buttons.set_margin_end(5)
        clear_btn = Gtk.Button.new_with_label("Delete all")
        clear_btn.connect("clicked", lambda b: self.clear_book_bookmarks())
        buttons.pack_start(clear_btn, False, False, 0)
        self.missing_btn = Gtk.Button()
        self.missing_btn.connect("clicked", lambda b: self.remove_missing_bookmarks())
        buttons.pack_end(self.missing_btn, False, False, 0)
        vbox.pack_start(buttons, False, False, 0)
        self.popover.add(vbox)
        self.fill_bookmarks()
        self.popover.show_all()
        GLib.idle_add(self.fit_list_window, self.popover, vbox, width)

    def on_bookmark_press(self, widget, event):
        if event.button != Gdk.BUTTON_PRIMARY:
            return False
        if isinstance(widget, Gtk.ListBoxRow):
            row = widget
        else:
            row = self.bookmark_list.get_row_at_y(int(event.y))
        if row is None or getattr(row, 'bookmark', None) is None:
            return False
        GLib.idle_add(self.jump_bookmark, row.bookmark)
        return True

    def fit_list_window(self, window, widget, width):
        try:
            height = widget.get_preferred_height_for_width(width)[1]
        except Exception:
            return False
        if window.get_visible():
            cap = int((getattr(self, 'screen_height', 0) or 800) * DIALOG_HEIGHT)
            window.resize(width, max(DIALOG_MIN_HEIGHT, min(height, cap)))
        return False

    def fill_bookmarks(self):
        for child in self.bookmark_list.get_children():
            self.bookmark_list.remove(child)
        missing = sum(1 for bookmark in self.bookmarks if not os.path.exists(bookmark['book']))
        self.missing_btn.set_label(f'Remove lost ({missing})')
        self.missing_btn.set_sensitive(missing > 0)
        if not self.bookmarks:
            label = Gtk.Label(label='No bookmarks')
            label.set_margin_top(20)
            label.set_margin_bottom(20)
            self.bookmark_list.add(label)
        for path, group in self.bookmark_groups():
            for ordinal, bookmark in enumerate(sorted(group, key=lambda b: b['offset']), 1):
                self.bookmark_list.add(self.make_bookmark_row(ordinal, bookmark))
        self.bookmark_list.show_all()

    def make_bookmark_row(self, ordinal, bookmark):
        row = Gtk.ListBoxRow()
        box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=5)
        box.set_margin_start(10)
        box.set_margin_end(5)
        box.set_margin_top(4)
        box.set_margin_bottom(4)
        inner = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        head = Gtk.Label(label=bookmark.get('text') or '(start of book)', xalign=0)
        head.set_ellipsize(Pango.EllipsizeMode.END)
        self.set_font_px(head, 'label', BOOKMARK_FONT)
        info = Gtk.Label(label=f"{ordinal}. {os.path.basename(bookmark['book'])} · "
                               f"{int(round(bookmark.get('fraction', 0) * 100))}% · {bookmark.get('date', '')}",
                         xalign=0)
        info.set_ellipsize(Pango.EllipsizeMode.END)
        info.get_style_context().add_class('dim-label')
        self.set_font_px(info, 'label', BOOKMARK_INFO_FONT)
        inner.pack_start(head, False, False, 0)
        inner.pack_start(info, False, False, 0)
        box.pack_start(inner, True, True, 0)
        delete_btn = Gtk.Button.new_with_label('×')
        delete_btn.set_relief(Gtk.ReliefStyle.NONE)
        delete_btn.set_valign(Gtk.Align.CENTER)
        delete_btn.connect("clicked", lambda b, item=bookmark: self.delete_bookmark(item))
        box.pack_end(delete_btn, False, False, 0)
        row.add(box)
        row.bookmark = bookmark
        row.connect("activate", lambda r: self.jump_bookmark(r.bookmark))
        row.connect('button-press-event', self.on_bookmark_press)
        return row

    def toast(self, text):
        if getattr(self, 'toast_frame', None) is None:
            self.toast_frame = Gtk.Frame(shadow_type=Gtk.ShadowType.OUT)
            self.toast_label = Gtk.Label()
            self.set_font_px(self.toast_label, 'label', TOAST_FONT)
            self.toast_label.set_margin_top(6)
            self.toast_label.set_margin_bottom(6)
            self.toast_label.set_margin_start(12)
            self.toast_label.set_margin_end(12)
            self.toast_frame.add(self.toast_label)
            self.toast_frame.set_halign(Gtk.Align.END)
            self.toast_frame.set_valign(Gtk.Align.START)
            self.toast_frame.set_margin_top(16)
            self.toast_frame.set_margin_end(16)
            self.overlay.add_overlay(self.toast_frame)
        self.toast_label.set_text(text)
        self.toast_frame.show_all()
        GLib.timeout_add(TOAST_TIMEOUT, self.hide_toast)

    def hide_toast(self):
        self.toast_frame.hide()
        return False

    def on_key_press(self, widget, event):
        ctrl = event.state & Gdk.ModifierType.CONTROL_MASK
        for item in self.hotkeys_table:
            if item is None:
                continue
            if event.keyval in item[3] and ctrl == item[2]:
                item[4]()
                return True
        return False

    def on_escape(self):
        if self.popover:
            self.close_popover()
        elif self.context_menu_visible:
            self.context_menu.popdown()
            self.context_menu_visible = False
        elif self.window.get_window().get_state() & Gdk.WindowState.FULLSCREEN:
            self.window.unfullscreen()

    def on_touch_event(self, widget, event):
        if event.type == Gdk.EventType.TOUCH_BEGIN:
            self.touch_state = 1
            self.touch_start_x = event.x
            self.touch_start_y = event.y
            return True
        elif event.type == Gdk.EventType.TOUCH_UPDATE:
            if self.touch_state == 1:
                dx = event.x - self.touch_start_x
                if abs(dx) > self.touch_swipe_threshold:
                    if dx > 0:
                        self.prev_page()
                    else:
                        self.next_page()
                    self.touch_state = 0
                    return True
        elif event.type == Gdk.EventType.TOUCH_END:
            if self.touch_state == 1 and abs(event.y - self.touch_start_y) <= self.touch_swipe_threshold:
                now = time.time()
                double = (now - self.touch_last_time < TOUCH_DOUBLE
                          and abs(event.x - self.touch_last_x) <= self.touch_swipe_threshold
                          and abs(event.y - self.touch_last_y) <= self.touch_swipe_threshold)
                self.touch_last_time = 0 if double else now
                self.touch_last_x = event.x
                self.touch_last_y = event.y
                self.close_popover()
                if double:
                    self.toggle_fullscreen()
                else:
                    self.open_link_at(event.x, event.y)
            self.touch_state = 0
            return True
        return False

    def next_page(self):
        vadj = self.text_scrolled.get_vadjustment()
        page_size = vadj.get_page_size()
        if page_size <= 0:
            return
        vadj.set_value(min(vadj.get_value() + page_size, max(vadj.get_upper() - page_size, 0)))

    def prev_page(self):
        vadj = self.text_scrolled.get_vadjustment()
        page_size = vadj.get_page_size()
        if page_size <= 0:
            return
        vadj.set_value(max(vadj.get_value() - page_size, 0))

    def scroll_down(self):
        vadj = self.text_scrolled.get_vadjustment()
        vadj.set_value(min(vadj.get_value() + vadj.get_step_increment(), max(vadj.get_upper() - vadj.get_page_size(), 0)))

    def scroll_up(self):
        vadj = self.text_scrolled.get_vadjustment()
        vadj.set_value(max(vadj.get_value() - vadj.get_step_increment(), 0))

    def line_height(self):
        try:
            y, height = self.text_view.get_line_yrange(self.text_buffer.get_start_iter())
        except Exception:
            return None
        return height if height > 0 else None

    def update_adjustments(self):
        vadj = self.text_scrolled.get_vadjustment()
        if vadj is None:
            return
        step = self.line_height() or 20
        page = vadj.props.page_size
        if abs(vadj.props.step_increment - step) > 0.5:
            vadj.props.step_increment = step
        if abs(vadj.props.page_increment - page) > 0.5:
            vadj.props.page_increment = page

    def on_size_allocate(self, widget, allocation):
        self.update_adjustments()

    def run(self):
        self.app.run(None)

if __name__ == "__main__":
    reader = BookReader()
    reader.run()
