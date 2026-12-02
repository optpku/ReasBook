"""Add stable links from literature graph items to matching Verso declarations."""

from __future__ import annotations

from collections import defaultdict
import html
import json
from pathlib import Path
import re
from urllib.parse import quote

from reasbook_sdk_common import atomic_write_json, atomic_write_text

_DECLARATION = re.compile(
    r'(?P<block><code class="hl lean block"[^>]*>)'
    r'.*?(?:theorem|lemma|def|abbrev|structure|class|inductive)'
    r'.*?(?:<a[^>]*>)?<span class="const token"[^>]*>(?P<name>[^<]+)</span>',
    re.S,
)


def link_book_verso(site: Path) -> int:
    """Insert one anchor per mapped declaration and record its relative URL."""
    site = Path(site)
    count = 0
    for root in (site, *sorted(site.glob("versions/*"))):
        for graph in sorted(root.glob("theorem-maps/books/*/data.json")):
            book = root / "books" / graph.parent.name
            if not book.is_dir():
                continue
            data = json.loads(graph.read_text(encoding="utf-8"))
            by_page = defaultdict(list)
            for item in data.get("items", []):
                file = Path(str(item.get("file", "")))
                if file.is_absolute() or ".." in file.parts or file.suffix != ".lean":
                    continue
                page = book / file.with_suffix("").as_posix().lower() / "index.html"
                if page.is_file():
                    by_page[page].append(item)
            for page, items in by_page.items():
                source = page.read_text(encoding="utf-8")
                by_name = defaultdict(list)
                for match in _DECLARATION.finditer(source):
                    by_name[html.unescape(match.group("name"))].append(match)
                changed = False
                for item in items:
                    found = by_name.get(item.get("declaration", "")) or []
                    if len(found) != 1:
                        continue
                    anchor = "lean-" + str(item["id"])
                    block = found[0].group("block")
                    if "id=" not in block:
                        start = found[0].start("block")
                        source = source[:start] + source[start:].replace(
                            "<code ", '<code id="' + anchor + '" ', 1
                        )
                        changed = True
                    relative = page.parent.relative_to(root).as_posix()
                    url = "../../../" + quote(relative, safe="/") + "/#" + quote(anchor, safe="")
                    if item.get("versoUrl") != url:
                        item["versoUrl"] = url
                        changed = True
                    count += 1
                if changed:
                    atomic_write_text(page, source)
            original = json.loads(graph.read_text(encoding="utf-8"))
            if data != original:
                atomic_write_json(graph, data)
    return count
