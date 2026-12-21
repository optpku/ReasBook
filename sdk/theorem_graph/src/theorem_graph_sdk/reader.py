"""Install the shared theorem-map reader over curated map assets."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil

from reasbook_sdk_common import atomic_write_json, atomic_write_text

from .errors import GraphRenderError
from .legacy import literal_items

ASSETS = Path(__file__).with_name("resources") / "assets"


def _read(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def _templates(page: str) -> dict[str, str]:
    return {
        identifier: body
        for identifier, body in re.findall(
            r'<template id="statement-([^"]+)">(.*?)</template>', page, re.S
        )
        if body.strip()
    }


def _prepare_paper_data(root: Path, path: Path) -> None:
    if path.name != "paper-data.json" or not (root / "paper-statements.json").is_file():
        return
    payload = _read(path)
    excerpts = _read(root / "paper-statements.json")
    source = {item["id"]: item for item in excerpts["items"]}
    code_path = root / "paper-lean.json"
    code = _read(code_path)["declarations"] if code_path.is_file() else {}
    for item in payload.get("items", []):
        original = source.get(item["id"])
        if original is None:
            raise GraphRenderError("paper statement inventory mismatch")
        item["statementHtml"] = original["statementHtml"]
        item["leanExcerpts"] = []
        for related in item.get("relatedDeclarations", []):
            record = code.get(related["declaration"])
            if record is None or record["file"] != related["file"] or record["startLine"] != related["line"]:
                raise GraphRenderError("Lean source mismatch for " + related["declaration"])
            item["leanExcerpts"].append({**related, "leanCode": record["code"]})
    atomic_write_json(path, payload)


def _add_witnesses(root: Path, path: Path) -> None:
    payload = _read(path)
    items = {item["id"]: item for item in payload.get("items", [])}
    changed = False
    for witness in payload.get("edgeWitnesses", []):
        if witness.get("evidence") != "curated-paper-proof":
            continue
        target, source = items.get(witness.get("target")), witness.get("source")
        if target is None or source not in items or source not in target.get("dependencies", []):
            raise GraphRenderError("paper-proof witness outside published graph")
        proof = target.setdefault("proofDependencies", [])
        if source not in proof:
            proof.append(source)
            changed = True
    if changed:
        atomic_write_json(path, payload)


def install_reader(root: Path) -> bool:
    """Replace a curated renderer while preserving its paper and proof-route data."""

    root = Path(root)
    index, app = root / "index.html", root / "app.js"
    # A data-backed map can rely entirely on the SDK for its reader.
    data = root / "data.json"
    if not index.is_file() or not (data.is_file() or app.is_file()):
        return False
    previous = index.read_text(encoding="utf-8")
    if not data.is_file():
        metadata = root / "metadata.json"
        if not metadata.is_file():
            return False
        try:
            items = literal_items(app.read_text(encoding="utf-8"))
        except ValueError:
            return False
        statements = _templates(previous)
        for item in items:
            item["statementHtml"] = statements.get(item["id"], "")
            item["dependencyEvidence"] = "curated"
        payload = {
            "schemaVersion": 2,
            "project": _read(metadata).get("project", {}),
            "items": items,
            "generation": {"mode": "curated-static"},
        }
        atomic_write_json(data, payload)
    payload = _read(data)
    if payload.get("schemaVersion") not in (1, 2) or not isinstance(payload.get("items"), list):
        raise GraphRenderError("unsupported graph payload under " + str(root))
    _add_witnesses(root, data)
    for filename in ("paper-data.json", "overview-data.json"):
        paper = root / filename
        if paper.is_file():
            _prepare_paper_data(root, paper)
            _add_witnesses(root, paper)
    page = (ASSETS / "index.html").read_text(encoding="utf-8")
    links = re.findall(
        r'<link\b[^>]*href="[^"]*(?:katex\.min|lean-code|proof-navigation)\.css"[^>]*>',
        previous,
    )
    scripts = re.findall(
        r'<script>\s*window\.MathJax\s*=.*?</script>|'
        r'<script\b[^>]*src="[^"]*(?:tex-chtml|lean-code)\.js(?:\?[^" ]*)?"[^>]*></script>',
        previous,
        re.S,
    )
    page = page.replace("</head>", "\n".join(links + scripts) + "\n</head>")
    nav = re.search(r'<nav class="proof-navigation"[^>]*>.*?</nav>', previous, re.S)
    if nav:
        page = page.replace("<body>", "<body>\n" + nav.group(0), 1)
    for filename in ("paper-data.json", "overview-data.json"):
        if (root / filename).is_file():
            default = "lean" if filename == "paper-data.json" else "paper"
            page = page.replace("<body>", f'<body data-paper-file="{filename}" data-default-view="{default}">', 1)
            switch = (
                '<nav class="view-switch" aria-label="Node labels">'
                '<a id="paperViewLink" href="?view=paper">Paper numbers</a>'
                '<a id="leanViewLink" href="?view=lean">Lean declarations</a></nav>'
            )
            page = page.replace('<div class="index-controls">', '<div class="index-controls">\n' + switch, 1)
            break
    atomic_write_text(index, page)
    for filename in ("app.js", "styles.css"):
        shutil.copyfile(ASSETS / filename, root / filename)
    shutil.copytree(ASSETS / "vendor", root / "vendor", dirs_exist_ok=True)
    return True
