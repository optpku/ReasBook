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


# In a chapter with several results, deep links should update the chapter
# toolbar too. The adjacent links still work with JavaScript disabled.
_RESULT_NAV = """
<script>
(function () {
  var nav = document.querySelector("article .reader-attribution");
  if (!nav) return;
  var links = Array.from(nav.querySelectorAll("a"));
  var original = links.map(function (a) { return a.getAttribute("href"); });
  function syncResult() {
    var block = document.getElementById(location.hash.slice(1));
    var row = block && block.classList.contains("paper-result") ? block : null;
    links.forEach(function (a, i) {
      var match = row && row.querySelectorAll("a")[i];
      a.setAttribute("href", match ? match.getAttribute("href") : original[i]);
    });
  }
  syncResult();
  window.addEventListener("hashchange", syncResult);
}());
</script>
"""


def _add_dfp_toolbar(source: str, module: str, commit: str, project_id: str) -> str:
    """Keep existing resource links or add them alongside the generated author credit."""
    if re.search(r'\?view=paper(?:#[\w-]+)?">Theorem map</a>', source):
        return source
    base = re.search(r"""<base href=["'](/[^"']*/versions/v[0-9.]+/)["']""", source)
    if not base or not re.fullmatch(r"DFPWolfe\.AdaptivePolar(?:\.\w+)+", module):
        return source
    path = module.replace(".", "/")
    prefix = html.escape(base[1], quote=True)
    graph = prefix + "theorem-maps/papers/dfp-counterexample/?view=paper"
    docs = prefix + "docs/ReasBook/" + path + ".html"
    link = ("https://github.com/optpku/ReasBook/blob/" + quote(commit, safe="")
            + "/ReasBook/Papers/" + project_id + "/" + path + ".lean")
    menu = (f'<div class="reader-attribution"><p><a href="{graph}">Theorem map</a> · '
            f'<a href="{docs}">Docs</a> · <a href="{link}#L1">Lean source</a></p></div>')
    return source.replace("</h1>", "</h1>" + menu, 1)



def link_dfp_verso(site: Path) -> int:
    """Join the numbered DFP graph and its Verso chapters at declaration anchors."""
    count = 0
    for graph in sorted(Path(site).glob("versions/*/theorem-maps/papers/dfp-counterexample/overview-data.json")):
        sections = graph.parents[3] / "papers/dfp-counterexample/sections"
        if not sections.is_dir():
            continue
        by_section = defaultdict(list)
        overview = json.loads(graph.read_text(encoding="utf-8"))
        modules = overview.get("readingModules", {})
        for item in overview["items"]:
            slug = item.get("versoSection")
            if slug and re.fullmatch(r"adaptive-[a-z0-9-]+", slug):
                by_section[slug].append(item)
        context = graph.with_name("release-context.json")
        project = (json.loads(context.read_text(encoding="utf-8")) if context.is_file() else overview).get("project", {})
        for slug in sorted(set(by_section) | set(modules)):
            if not re.fullmatch(r"adaptive-[a-z0-9-]+", slug):
                continue
            items = by_section[slug]
            page = sections / slug / "index.html"
            if not page.is_file():
                continue
            source = page.read_text(encoding="utf-8")
            if 'class="paper-result"' in source:
                continue
            if slug in modules and project.get("commit"):
                original = source
                project_id = "DFP-Counterexample" if project.get("id") == "DFP-Counterexample" else "DFP_wolfe_local"
                source = _add_dfp_toolbar(original, modules[slug], project["commit"], project_id)
                if not items and source != original:
                    atomic_write_text(page, source)
            if not items:
                continue
            toolbar = re.search(r"""<div class=["']?reader-attribution["']?><p>(.*?)</p></div>""",
                                source, re.S)
            if not toolbar:
                raise ValueError('Missing Verso resource links in ' + slug)
            links = re.findall(r'<a href="([^"]+)">([^<]+)</a>', toolbar[1])
            if len(links) != 3 or "?view=paper" not in links[0][0]:
                raise ValueError("Invalid Verso resource links in " + slug)
            urls = [link[0].split("#")[0] for link in links]
            names = [link[1] for link in links]
            first = None
            for item in items:
                name = re.escape(item["declaration"].split(".")[-1])
                # Match the binder, never a reference in another proof.
                pattern = (r'<code class="hl lean block"[^>]*>\s*<span [^>]*>(?:theorem|lemma)</span>'
                           r'(?:\s|<span [^>]*>\s*</span>)*<a [^>]*><span [^>]*>' + name + r'</span>')
                matches = list(re.finditer(pattern, source))
                if len(matches) != 1:
                    raise ValueError("Missing unique Verso binder for " + item["declaration"])
                key = quote(item["id"], safe="-")
                hrefs = [urls[0] + "#" + key, urls[1] + "#" + quote(item["declaration"]),
                         urls[2] + f'#L{int(item["line"])}-L{int(item["endLine"])}']
                if first is None:
                    first = hrefs
                label = html.escape(item["label"])
                result = (f'<div class="paper-result" id="paper-{key}" style="scroll-margin-top:4rem">'
                          f'<strong>{label}</strong> · ' +
                          " · ".join(f'<a href="{url}">{title}</a>' for url, title in zip(hrefs, names))
                          + '<small class="dfp-code-hint">Scroll horizontally to read long Lean lines ↔</small></div>')
                start = matches[0].start()
                source = source[:start] + result + source[start:]
                count += 1
            # Use the first paper number as the default for shared chapters.
            header = toolbar[0]
            for (url, _), target in zip(links, first):
                header = header.replace('href="' + url + '"', 'href="' + target + '"')
            source = source.replace(toolbar[0], header, 1)
            source = source.replace("</head>", (
                "<style>.dfp-code-hint{display:none}"
                "@media(max-width:820px){.dfp-code-hint{display:block;color:inherit;margin-top:.4em}}"
                "</style></head>"
            ), 1)
            if len(items) > 1:
                source = source.replace("</body>", _RESULT_NAV + "</body>", 1)
            atomic_write_text(page, source)
        guide = sections / "adaptive-guide/index.html"
        if guide.is_file() and by_section:
            text = guide.read_text(encoding="utf-8")
            updated = text
            for slug, items in by_section.items():
                for item in items:
                    label = html.escape(item["label"])
                    # Verso resolves these paths relative to the version-level base.
                    url = "papers/dfp-counterexample/sections/" + slug + "/#paper-" + quote(item["id"])
                    updated = updated.replace(label + ", <code>", f'<a href="{url}">{label}</a>, <code>', 1)
            if updated != text:
                atomic_write_text(guide, updated)
        if "adaptive-entries" in by_section:
            preparatory = sections / "adaptive-cycles/index.html"
            if preparatory.is_file():
                text = preparatory.read_text(encoding="utf-8")
                updated = text.replace('?view=paper">Theorem map</a>', '?view=paper#lemma-4">Theorem map</a>', 1)
                if updated != text:
                    atomic_write_text(preparatory, updated)
    return count
