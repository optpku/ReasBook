#!/usr/bin/env python3
"""Prepare the adaptive polar manuscript view and the independent Lean proof DAG.

The compiled input is the unmodified output of ReasBook's Extract.lean for
project id AdaptivePolar and root DFPWolfe.AdaptivePolar.Paper. The nine numbered statements
include the equations needed to read them. The manuscript stays external.
"""
from __future__ import annotations

import argparse
from collections import deque
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
import subprocess

from extract_paper_statements import BLOCK, LABEL, extract, render


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "DFPWolfe.AdaptivePolar."
MANUSCRIPT = "main(3).tex"
DIGEST = "2787abd8145024643430bad33bca339e5d8ef33227ee344c4f9b05a8db209816"
RESULTS = [
    ("thm:main", "Counterexample for arbitrary strong Wolfe parameters",
     ["strongWolfeCounterexample", "GeneralWolfe.planarCertificate", "GeneralWolfe.existsReference"]),
    ("thm:planar-convergence", "Planar convergence under weak Wolfe",
     ["planarConvergenceOfStrongConvex", "planarConvergence", "Projection.StepBounds.positiveLimit"]),
    ("lem:polar-dfp", "Polar step and inverse update",
     ["uniquePolarStep_iff", "polarStepFormula", "polarInverseUpdate_iff"]),
    ("lem:fixed-continuation", "Even and odd entry estimates with fixed scale bounds",
     ["concreteEntryContinuation", "Example.initialMatrices", "Reference.rawCycle",
      "WorkedCycle.polarUpdates", "WorkedCycle.nextBoundary", "concreteScaleAsymptotics"]),
    ("lem:fixed-geometry", "Radial products, separation and Wolfe ratios",
     ["Example.concreteGeometry"]),
    ("lem:fixed-realization", "Interpolation with a half-Hölder Hessian",
     ["Example.concreteRealization", "realizeSeparatedData"]),
    ("thm:concrete", "The explicit planar counterexample",
     ["Example.concreteCounterexample"]),
    ("cor:identity-initialization", "Identity initial inverse Hessian",
     ["identityInitialization"]),
    ("lem:planar-degeneration", "Projected distance and secant degeneration",
     ["planarDegeneration", "Projection.StepBounds.degeneration"]),
]

# Each edge cites a checkable proof passage, including references to formulas
# or to a proof argument that is reused with different parameter choices.
EVIDENCE = [
    (3, 4, 729, 732, "eq:fixed-update", "Scale the polar inverse update."),
    (4, 5, 875, 878, "lem:fixed-continuation", "The continued recurrence determines the radius products."),
    (5, 6, 1142, 1146, "lem:fixed-geometry", "Use accumulation on the circle in the interpolation argument."),
    (3, 7, 1252, 1255, "lem:polar-dfp", "Recover DFP steps from the prescribed gradients."),
    (4, 7, 1252, 1255, "lem:fixed-continuation", "Recover the successive matrices by induction."),
    (5, 7, 1255, 1257, "lem:fixed-geometry", "Use the Wolfe estimates and the accumulation set."),
    (6, 7, 1249, 1253, "eq:fixed-hessian-bound", "Use the interpolated jets and Hessian bounds."),
    (3, 1, 1592, 1596, "lem:polar-dfp", "Recover the DFP steps in the general construction."),
    (4, 1, 1438, 1442, "lem:fixed-continuation", "Adapt the continuation induction."),
    (5, 1, 1560, 1565, "lem:fixed-geometry", "Adapt the separation and radius estimates."),
    (6, 1, 1592, 1595, "lem:fixed-realization", "Repeat the interpolation with disjoint supports."),
    (1, 8, 1663, 1666, "thm:main", "Apply the counterexample with tolerance one half."),
    (9, 2, 1836, 1839, "lem:planar-degeneration", "Control the limit of the projected distance."),
]


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write(path: Path, obj: dict) -> None:
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")


def statements(path: Path, renderer: list[str]) -> tuple[list[dict], int]:
    if sha(path.read_bytes()) != DIGEST:
        raise ValueError("Review all statement labels and proof passages for this revision")
    tex = path.read_text()
    # Every numbered display row in this snapshot has one equation label.
    # There are no counter resets or manual tags.
    eqs = [key for key in LABEL.findall(tex) if key.startswith("eq:")]
    if len(eqs) != 53 or len(set(eqs)) != 53:
        raise ValueError("Unexpected equation inventory")
    refs = {key: n for n, key in enumerate(eqs, 1)}
    items = []
    for n, (block, (key, _, _)) in enumerate(zip(BLOCK.finditer(tex), RESULTS, strict=True), 1):
        refs[key] = n
        items.append(dict(id=f"{block[1]}-{n}", label=f"{block[1].title()} {n}", texLabel=key))
    aux = "".join(r"\newlabel{" + key + "}{{" + str(n) + "}}" for key, n in refs.items())
    rows = extract(tex, aux, {"items": items})
    # Print-layout spacing directives carry no mathematical content. Keep
    # them in statementLatex and its digest, including directives inside the displays.
    display = [dict(row, statementLatex=re.sub(
        r"\\setlength\{\\(?:above|below)displayskip\}\{[^}]*\}|\\setlength\{\\jot\}\{[^}]*\}",
        "", row["statementLatex"])) for row in rows]
    total = render(display, renderer)
    for row, html in zip(rows, display, strict=True):
        row.update(statementHtml=html["statementHtml"], formulaCount=html["formulaCount"])
    return rows, total


def reading_equations(tex: str, renderer: list[str]) -> dict:
    """Extract the displays needed to read statements without the manuscript."""
    # The labels have already passed the pinned manuscript and numbering checks.
    labels = [key for key in LABEL.findall(tex) if key.startswith("eq:")]
    names = {
        1: "DFP inverse Hessian update", 2: "Sufficient decrease (Armijo)",
        3: "Weak Wolfe curvature", 4: "Strong Wolfe curvature",
        5: "Perturbed quadratic objective", 6: "Polar matrix and slope",
        7: "Polar step and gradient change", 8: "Radius ratio",
        9: "Polar inverse update", 11: "Initial matrices",
        12: "Cycle scale", 13: "Turns and radial gradients", 26: "Radii and iterates",
    }
    equations = {}
    for number, title in names.items():
        marker = "\\label{" + labels[number - 1] + "}"
        before, after = tex.split(marker)
        if number in (2, 3):  # Individual rows of the Wolfe conditions in align.
            formula = before.rstrip().splitlines()[-1].strip().rstrip(",.").replace("&", "")
        else:
            if not before.endswith(r"\begin{equation}"):
                raise ValueError(f"Unexpected display for {marker}")
            formula = after.split(r"\end{equation}", 1)[0].strip().rstrip(",.")
        equations[str(number)] = dict(title=title, tex=formula)
    level = re.search(r"\$(\\mathcal L_0=.*?)\$", tex)
    if not level:
        raise ValueError("Missing initial level set")
    equations["level"] = dict(title="Initial level set", tex=level[1])
    formulas = [dict(tex=eq["tex"], display=True) for eq in equations.values()]
    result = subprocess.run(renderer, input=json.dumps(formulas), text=True,
                            capture_output=True, check=True)
    for eq, markup in zip(equations.values(), json.loads(result.stdout), strict=True):
        eq["html"] = markup
    return equations



def theorem_sources(compiled: Path) -> tuple[dict, dict]:
    [project] = json.loads(compiled.read_text())
    if project["id"] != "AdaptivePolar" or project["rootModule"] != PREFIX + "Paper":
        raise ValueError("Wrong Lean environment")
    raw = {d["name"]: d for d in project["declarations"]}
    sources = {}
    for name, decl in sorted(raw.items()):
        if not (name.startswith(PREFIX) and decl["kind"] == "theorem" and decl["docString"]):
            continue
        path = ROOT / Path(*decl["moduleName"].split(".")).with_suffix(".lean")
        lines = path.read_text().splitlines()
        start = decl["line"] - 1
        if not lines[start].startswith("/--"):
            continue
        # Lean's range starts at the docstring. Skip generated auxiliaries
        # and fields, which may have inherited a declaration range.
        head = next(i for i in range(start, len(lines)) if "-/" in lines[i]) + 1
        while lines[head].startswith(("@[", "set_option ")):
            head += 1
        match = re.match(r"(?:theorem|lemma)\s+(\S+)", lines[head])
        if not match or not name.endswith("." + match[1]):
            continue
        stop = next((i for i in range(head + 1, len(lines)) if
                     re.match(r"^(?:/[-*]|end\b|namespace\b|open\b|section\b|omit\b|variable\b|set_option\b)",
                              lines[i])), len(lines))
        code = "\n".join(lines[head:stop]).rstrip()
        sources[name] = dict(declaration=name, line=head + 1, endLine=head + 1 + code.count("\n"),
                             file=path.relative_to(ROOT.parents[1]).as_posix(),
                             sourceSha256=sha(path.read_bytes()), leanCode=code)
    if len(sources) != 313:
        raise ValueError(f"Expected 313 public theorems, found {len(sources)}")
    return raw, sources


def project_paths(raw: dict, sources: dict, start: str, field: str) -> dict:
    """Stop each compiled dependency path at its first displayed theorem."""
    found = {}
    queue = deque([[start, d] for d in sorted(raw[start][field])])
    seen = {start}
    while queue:
        path = queue.popleft()
        name = path[-1]
        if name in seen:
            continue
        seen.add(name)
        if name in sources:
            found[name] = path
        else:
            queue.extend(path + [d] for d in sorted(raw[name]["dependencies"]) if d not in seen)
    return found


def compiled_view(raw: dict, sources: dict) -> tuple[list, list]:
    items, edges = [], []
    for name, src in sources.items():
        decl = raw[name]
        short = name.removeprefix(PREFIX)
        item = {k: v for k, v in src.items() if k != "leanCode"}
        item.update(id=short, label=short.rsplit(".", 1)[-1], title=short,
                    type="Theorem", section=decl["moduleName"].removeprefix(PREFIX),
                    statement=decl["docString"], dependencyEvidence="compiled")
        for field in ("statementDependencies", "proofDependencies"):
            paths = project_paths(raw, sources, name, field)
            item[field] = [dep.removeprefix(PREFIX) for dep in sorted(paths)]
            for dep, path in sorted(paths.items()):
                edges.append(dict(source=dep.removeprefix(PREFIX), target=short,
                                  evidence="compiled", kind=field, path=path))
        item["dependencies"] = sorted(set(item["statementDependencies"] + item["proofDependencies"]))
        items.append(item)
    return items, edges


def paper_view(rows: list, sources: dict, tex: str) -> tuple[list, list]:
    items, edges = [], []
    for n, (row, (_, title, names)) in enumerate(zip(rows, RESULTS, strict=True), 1):
        excerpts = [sources[PREFIX + name] for name in names]
        related = [{k: v for k, v in src.items() if k != "leanCode"} for src in excerpts]
        section = "main" if n in (1, 2, 8) else "planar" if n == 9 else "construction"
        item = dict(related[0], id=row["id"], label=row["label"], title=title,
                    type=row["label"].split()[0], section=section, texLabel=row["texLabel"],
                    statement=row["statementLatex"], statementHtml=row["statementHtml"],
                    statementSha256=row["statementSha256"], paperMapping=title,
                    statementSource=dict(manuscript=MANUSCRIPT, manuscriptSha256=DIGEST,
                                         startLine=row["sourceStartLine"], endLine=row["sourceEndLine"]),
                    relatedDeclarations=related, leanExcerpts=excerpts, dependencies=[],
                    statementDependencies=[], proofDependencies=[], dependencyEvidence="curated")
        items.append(item)
    for a, b, start, end, key, reason in EVIDENCE:
        if "{" + key + "}" not in "\n".join(tex.splitlines()[start-1:end]):
            raise ValueError(f"Missing witness {key} at lines {start}–{end}")
        source, target = items[a - 1], items[b - 1]
        for field in ("dependencies", "proofDependencies"):
            target[field].append(source["id"])
        edges.append(dict(source=source["id"], target=target["id"], evidence="curated-paper-proof",
                          manuscript=MANUSCRIPT, manuscriptSha256=DIGEST, startLine=start, endLine=end,
                          reason=reason))
    return items, edges


def graph(project: dict, items: list, witnesses: list, view: str) -> dict:
    deps = {x["id"]: x["dependencies"] for x in items}
    if len(deps) != len(items) or set(TopologicalSorter(deps).static_order()) != set(deps):
        raise ValueError("Inconsistent graph inventory")
    colors = [("#315fb5", "#e9effa"), ("#23745d", "#e4f2ed"), ("#7654a6", "#eee8f8"),
              ("#a35c26", "#f8eee2")]
    headings = {"main": "Main results", "planar": "Planar convergence",
                "construction": "Polar construction"}
    sections = []
    for i, key in enumerate(dict.fromkeys(item["section"] for item in items)):
        color, wash = colors[i % len(colors)]
        label = headings.get(key, key)
        sections.append(dict(id=key, label=label, short=label, color=color, wash=wash))
    mode = "curated-paper-numbered" if view == "paper" else "compiled"
    generation = dict(mode=mode, view=view, rootModule=PREFIX + "Paper",
                      manuscriptSha256=DIGEST, nodes=len(items), edges=sum(map(len, deps.values())),
                      scope=("Shared theorem counter of " + MANUSCRIPT if view == "paper" else
                             "Public theorems and lemmas in AdaptivePolar with internal dependencies "
                             "projected through definitions and auxiliary constants."))
    if view == "lean":
        generation.update(compiledItemCount=len(items), sourceOnlyItemCount=0,
                          dependencyModel="projected-lean-constant-paths")
    else:
        generation.update(dependencyModel="curated-paper-proof", curatedItemCount=len(items))
    return dict(schemaVersion=2, project=project, generation=generation, sections=sections,
                items=items, edgeWitnesses=witnesses)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manuscript", type=Path, required=True)
    parser.add_argument("--compiled", type=Path, required=True)
    parser.add_argument("--revision", required=True, help="Git source revision")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--renderer", nargs="+", required=True, help="KaTeX renderer command")
    args = parser.parse_args()
    project = dict(id="DFP-Counterexample", title="On the nonconvergence of the DFP method",
                   kind="papers", branch="v4.32.0", commit=args.revision, sourceRoot="ReasBook",
                   repository="https://github.com/optpku/ReasBook")
    raw, sources = theorem_sources(args.compiled)
    rows, count = statements(args.manuscript, args.renderer)
    lean = graph(project, *compiled_view(raw, sources), "lean")
    paper = graph(project, *paper_view(rows, sources, args.manuscript.read_text()), "paper")
    paper["equations"] = reading_equations(args.manuscript.read_text(), args.renderer)
    root = args.output
    root.mkdir(parents=True, exist_ok=True)
    write(root / "data.json", lean)
    write(root / "overview-data.json", paper)
    write(root / "metadata.json", dict(schemaVersion=1, project=project,
                                      nodes=lean["generation"]["nodes"], edges=lean["generation"]["edges"],
                                      generation=lean["generation"], paper=paper["generation"],
                                      formulaCount=count))
    print(json.dumps([lean["generation"], paper["generation"]], ensure_ascii=False))


if __name__ == "__main__":
    main()
