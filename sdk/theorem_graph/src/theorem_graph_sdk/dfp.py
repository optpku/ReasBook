"""Publish the paper-numbered DFP map at the project's stable URL."""

from __future__ import annotations

import hashlib
import json
import re
import shutil
from datetime import date
from pathlib import Path

from reasbook_sdk_common import atomic_write_json, atomic_write_text

from .errors import GraphRenderError

PAPER_DIR = "adaptive"
PROJECT = "DFP-Counterexample"


def paper_root(source: Path) -> Path:
    """Earlier branches without the numbered manuscript keep their own reader."""
    if source.parent.name in {PROJECT, "DFP_wolfe_local"} and (source / PAPER_DIR / "overview-data.json").is_file():
        return source / PAPER_DIR
    return source


def _attach_sources(root: Path, output: Path) -> None:
    """Use the same checked line ranges in the paper and declaration views."""
    data_path = output / "data.json"
    overview_path = output / "overview-data.json"
    data = json.loads(data_path.read_text(encoding="utf-8"))
    overview = json.loads(overview_path.read_text(encoding="utf-8"))
    manifest = root / "tools/verso_modules.json"
    sections = {}
    if manifest.is_file():
        for chapter in json.loads(manifest.read_text(encoding="utf-8"))["modules"]:
            if not re.fullmatch(r"[a-z0-9-]+", chapter["slug"]):
                raise GraphRenderError("invalid DFP section slug")
            sections[chapter["module"].replace(".", "/") + ".lean"] = chapter["slug"]
        overview["readingModules"] = {
            slug: path.removesuffix(".lean").replace("/", ".") for path, slug in sections.items()
        }
    sources = {}
    records = {}
    for item in data["items"]:
        name = item["file"]
        if name not in sources:
            path = (root.parent.parent / name).resolve()
            if not path.is_relative_to(root) or path.suffix != ".lean":
                raise GraphRenderError(f"invalid DFP source path: {name}")
            content = path.read_bytes()
            sources[name] = hashlib.sha256(content).hexdigest(), content.decode().splitlines()
        digest, lines = sources[name]
        start, end = item["line"], item["endLine"]
        if digest != item["sourceSha256"] or not 1 <= start <= end <= len(lines):
            raise GraphRenderError(f"stale DFP source range: {name}:{start}")
        item["leanCode"] = "\n".join(lines[start - 1:end])
        records[item["declaration"]] = item

    for item in overview["items"]:
        section = sections.get(item["file"].removeprefix(f"Papers/{root.name}/"))
        if section:
            item["versoSection"] = section
        excerpts = item["leanExcerpts"]
        if not excerpts or excerpts[0]["declaration"] != item["declaration"]:
            raise GraphRenderError(f"missing primary proof for {item['label']}")
        for excerpt in excerpts:
            original = records.get(excerpt["declaration"])
            fields = ("file", "line", "endLine", "sourceSha256", "leanCode")
            if original is None or any(excerpt[key] != original[key] for key in fields):
                raise GraphRenderError(f"stale excerpt for {item['label']}")
            # A primary statement owns its round trip even when another
            # paper result also cites the declaration as supporting code.
            if excerpt is excerpts[0]:
                original["paperId"] = item["id"]
            else:
                original.setdefault("paperId", item["id"])
            if section and original["paperId"] == item["id"]:
                original["versoSection"] = section
    for payload, path in ((data, data_path), (overview, overview_path)):
        project = payload["project"]
        project["title"] = re.sub(r"\s*·\s*\d{8}$", "", project["title"])
        atomic_write_json(path, payload)


def prepare_reader(source: Path, output: Path) -> None:
    """Install proof assets and redirect legacy bookmarks without listing editions."""
    _attach_sources(source.parent, output)
    for name in ("lean-code.js", "lean-code.css", "proof-navigation.css"):
        shutil.copyfile(source / name, output / name)
    for name in ("katex", "juliamono"):
        shutil.copytree(source / "vendor" / name, output / "vendor" / name, dirs_exist_ok=True)
    index = output / "index.html"
    page = index.read_text(encoding="utf-8")
    page = page.replace("../vendor/katex/", "./vendor/katex/")
    page = page.replace("../proof-navigation.css", "./proof-navigation.css")
    page = page.replace("<body ", '<body data-proof-reader="true" ', 1)
    page = page.replace("<title>ReasBook Theorem Map</title>", "<title>DFP · Theorem Map</title>")
    page = page.replace("</head>", (
        '<link rel="stylesheet" href="./lean-code.css">\n'
        '<script src="./lean-code.js"></script>\n</head>'
    ))
    guide = f"../../../papers/dfp-counterexample/sections/{PAPER_DIR}-guide/"
    docs = "../../../docs/ReasBook/DFPWolfe/AdaptivePolar/Paper.html"
    nav = (
        '<nav class="proof-navigation" aria-label="DFP resources">'
        '<span class="navigation-label">DFP</span>'
        f'<a href="{guide}" data-verso="{guide}">Verso</a>'
        f'<a href="{docs}" data-docs="{docs}">Docs</a>'
        '</nav>'
    )
    page = re.sub(r'<nav class="proof-navigation".*?</nav>', nav, page, count=1, flags=re.S)
    atomic_write_text(index, page)
    # Date-based paths are incoming bookmarks only. The numbered reader
    # shares the paper anchors, while older proofs had unrelated node IDs.
    fixed = date(2025, 11, 24)
    numbered = date(2025, 12, 18)
    redirects = ("original", "v21", "latest", f"mp{fixed:%Y%m%d}", "archive")
    for route in (*redirects, f"mp{numbered:%Y%m%d}", PAPER_DIR):
        folder = output / route
        folder.mkdir(exist_ok=True)
        target = '"../"+location.search+location.hash' if route not in redirects else '"../?view=paper"'
        atomic_write_text(folder / "index.html", (
            '<!doctype html><html lang="en"><meta charset="utf-8"><title>DFP · Theorem Map</title>'
            f'<script>location.replace({target})</script>'
            '<a href="../?view=paper">Open the DFP theorem map</a></html>\n'
        ))
