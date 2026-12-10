## os-br

os-br is a simple e-book reader for people who read occasionally — open a
file and read it, with no library to manage. It supports FB2, zipped FB2
and EPUB, and keeps the few things that matter for casual reading: text
scaling, bookmarks, footnotes (FB2), a table of contents, touch
page-turning, and embedded images. Single Python file, no installation
required.

> Status **Alpha** (v26.12). Interfaces and CLI flags may change.

#### Features

- Faithful FB2 rendering: titled sections, paragraphs, epigraphs,
  citations, poems and images, with inline italic, bold, strikethrough and
  superscript; EPUB books open with their text, images and table of
  contents.
- Remembers the last book and reading position; text scale and bookmarks
  persist between sessions.
- Embedded images open in their own window on a click; FB2 footnote links
  open in a popup.
- Turn pages with a touch swipe or the keyboard; double-tap toggles
  fullscreen.
- Table of contents, go to page, search and copy; bookmarks keep a short
  quote and its location and can reopen the book.

#### Demo
![screenshot](demo/os-br.png)

#### Run
```shell
cd /tmp
curl -O https://raw.githubusercontent.com/pcpropalo/os-br/main/os-br.py
chmod +x os-br.py
./os-br.py
```
Pass a book file on the command line. Run without one to reopen the last
book where you left off, or open another file from the menu.

#### Dependencies

Not all of them are in your distribution's base set; install the missing
ones separately:

Required:

- `gtk3`, `pango`, `python`, `python-cairo`, `python-gobject`
- `gdk-pixbuf2` with loaders for the image formats inside the book
  (PNG/JPEG/…; SVG via `librsvg`)

#### Usage / Options

```shell
os-br.py /path/to/book
```

#### Desktop integration

To launch from the menu, save the text below as
`~/.local/share/applications/os-br.desktop` and replace
**`/absolute/path/to/...`** with the real full path — `~` and relative
paths are not expanded in `Exec`. If the entry does not appear, log out
and back in.

```ini
[Desktop Entry]
Type=Application
Name=os-br
Comment=Read FB2 and EPUB books
Exec=/absolute/path/to/os-br.py %f
Icon=x-office-document
Terminal=false
Categories=Office;Viewer;
MimeType=application/epub+zip;application/x-fictionbook+xml;
```

#### Configuration

The `Interface settings` block at the top of the script holds the reading
window proportions, font sizes, margins and dialog sizes; edit values in
place. Reading state — the last book, position, text scale and bookmarks —
is saved automatically in `os-br_config.json` next to the script.

#### License
MIT — see [LICENSE](LICENSE).
