"""Build the two Sendov theorem-map views from the compiled Paper module."""
import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import subprocess
import sys

PAPER = Path(__file__).resolve().parents[1]
REASBOOK = PAPER.parents[1]
PROJECT = PAPER.name
# Names select declarations for display; the SDK computes all edges from proof terms.
LANDMARKS = {
    "rootExcess_le": "Theorem A",
    "existsRootNearIterateDerivative": "Pointwise reduction (§2.1)",
    "sendov": "Classical Sendov (s = 1)",
    "phelps_rodriguez": "Phelps–Rodriguez",
    "sharpnessPolynomial_excess": "Sharpness example",
    "sharpnessConstant_le": "Optimal uniform constant",
    "rootExcess_eq_iff": "Equality in degree s + 1",
    "iterateDerivativeRootSetMean": "Root mean in degree s + 1",
    "existsRootNearDerivativeCombination": "Theorem 1.2",
    "rootConvexHullExcess_le": "Corollary 1.3",
    "normalizedWeightedDerivative": "Weighted derivative normalization",
    "weightedCounterexampleBounds": "Counterexample bounds",
    "weightedDerivative_originMoment_bound": "Origin moment estimate",
    "weightedDerivative_polarNorm_lower": "Polar integral estimate",
    "betaAffineMoment_le": "Lemma 3.6 (integer exponent, B < A)",
    "positive_of_bernsteinExpansion": "Lemma A.1 (positivity implication)",
    "weightedMajorants_lt_one": "Majorant estimate",
    "weightedProductMoments_incompatible": "Incompatible moment bounds",
    "weightedCounterexample_impossible": "Exclusion of a counterexample",
    "rootExcess_le_two_div_sqrt_three": "Theorem B (bound)",
    "rootExcess_eq_two_div_sqrt_three_iff": "Theorem B (equality)",
    "sharpQuarticUnitForm": "Extremal quartic factorization",
    "enclosingRadius_ge_sqrt_three_div_two": "Theorem 1.4 (bound)",
    "enclosingRadius_eq_sqrt_three_div_two_iff": "Theorem 1.4 (equality)",
    "enclosingRadius_exists_center": "Attaining disk center",
    "centeredTripleDiskBounds": "Centered ellipse bounds",
    "normalizedAlgebraicConditions": "Normalized algebraic conditions",
    "smallDiskRigidity": "Small-disk rigidity",
    "sharpDiskProductsAtOne": "Extremal triple products",
}
DECL = re.compile(
    r"^\s*(?:@\[.*?\]\s*)*(?:(?:private|noncomputable|protected|public|local|unsafe|partial)\s+)*"
    r"(theorem|lemma|def)\s+([^\s({:\[=]+)"
)


def inventory(raw):
    """Join source-written declarations to Lean's fully qualified constant names."""
    lookup = defaultdict(list)
    for row in raw:
        lookup[row["moduleName"], row["name"].split(".")[-1]].append(row)
    items = {}
    for path in sorted(PAPER.rglob("*.lean")):
        module = ".".join(path.relative_to(PAPER.parent).with_suffix("").parts)
        text = re.sub(r"/-[\s\S]*?-/", lambda m: "\n" * m[0].count("\n"), path.read_text())
        for line, source in enumerate(text.splitlines(), 1):
            match = DECL.match(source)
            if not match:
                continue
            kind, short = match.groups()
            rows = lookup[module, short.split(".")[-1]]
            if len(rows) > 1:
                rows = [r for r in rows if r["line"] <= line and r["name"].endswith(short)]
                rows = sorted(rows, key=lambda r: r["line"], reverse=True)
                if len(rows) > 1 and rows[0]["line"] != rows[1]["line"]:
                    rows = rows[:1]
            if len(rows) != 1 or rows[0]["name"] in items:
                raise ValueError(f"Cannot uniquely identify {module}:{line} {short}")
            row = rows[0]
            name = row["name"]
            file = path.relative_to(PAPER).as_posix()
            section = "Classical Sendov" if file.startswith("Sendov/Classical/") else path.stem
            items[name] = dict(id=name, declaration=name, label=short, file=file, line=line,
                               type={"def": "Definition", "lemma": "Lemma", "theorem": "Theorem"}[kind],
                               section=section, statement=row["docString"].strip(),
                               dependencyEvidence="compiled")
    return items


def make_graph(items, raw, identity, sections, contract, title_from_doc):
    by_name = {r["name"]: r for r in raw}
    selected = {name: name for name in items}
    output = []
    for name, original in items.items():
        item = original.copy()
        item["title"] = title_from_doc(item["statement"].split("\n\n")[0]) or item["label"]
        for field in ("statementDependencies", "proofDependencies"):
            item[field] = [n for n in contract(name, by_name, selected, field) if n != name]
        item["dependencies"] = sorted(set(item["statementDependencies"]) | set(item["proofDependencies"]))
        output.append(item)
    # A report is publishable only when every target resolves and the union is a DAG.
    graph = {item["id"]: item["dependencies"] for item in output}
    order = tuple(TopologicalSorter(graph).static_order())
    if set(order) != set(graph):
        raise ValueError("Unresolved graph dependency")
    return dict(schemaVersion=2, project=identity, sections=sections, items=output,
                generation=dict(mode="lean-environment", rootModule=PROJECT + ".Paper",
                                dependencyModel="statement-and-proof-v1", rawDeclarationCount=len(raw),
                                compiledItemCount=len(items), sourceOnlyItemCount=0))


def draw_overview(paper_items, raw, output, contract):
    """Render the two main proof branches with ReasBook's vendored Graphviz."""
    keys = (
        "sendov", "existsRootNearDerivativeCombination", "existsRootNearIterateDerivative",
        "rootExcess_le", "rootConvexHullExcess_le", "enclosingRadius_ge_sqrt_three_div_two",
        "enclosingRadius_eq_sqrt_three_div_two_iff", "rootExcess_le_two_div_sqrt_three",
        "rootExcess_eq_two_div_sqrt_three_iff",
    )
    compiled = {row["name"]: row for row in raw}
    selected = {name: name.split(".")[-1] for name in paper_items if name.split(".")[-1] in keys}
    if set(selected.values()) != set(keys):
        raise ValueError("Missing overview declaration")
    dot = [
        "digraph Sendov {",
        'graph [rankdir=LR, bgcolor="white", pad=0.24, ranksep=0.45, nodesep=0.3];',
        'node [shape=box, style="rounded,filled", fontname="Helvetica", fontsize=12, '
        'margin="0.14,0.1", fillcolor="#eef4fb", color="#698bb3", fontcolor="#203a56"];',
        'edge [color="#56718f", arrowsize=0.7];',
    ]
    for name, key in selected.items():
        label = json.dumps(paper_items[name]["label"], ensure_ascii=False)
        dot.append(f"{key} [label={label}];")
        for dependency in contract(name, compiled, selected, "proofDependencies"):
            if dependency != key:
                dot.append(f"{dependency} -> {key};")
    dot.append("}")
    runner = ("const viz=require(process.argv[1]);const dot=require('node:fs').readFileSync(0,'utf8');"
              "viz.instance().then(g=>process.stdout.write(g.renderString(dot,{format:'svg'})));")
    svg = subprocess.check_output(["node", "-e", runner, str(output / "vendor/viz-global.js")],
                                  input="\n".join(dot), text=True)
    (output / "overview.svg").write_text(svg)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk_checkout", type=Path, help="ReasBook main checkout with sdk/theorem_graph")
    args = parser.parse_args()
    sdk = args.sdk_checkout.resolve() / "sdk"
    sys.path[:0] = [str(sdk / name / "src") for name in ("theorem_graph", "common")]
    from theorem_graph_sdk.analysis import PALETTE, clean_title_text, contract_dependencies
    from theorem_graph_sdk.extractor import LeanEnvironmentExtractor
    from theorem_graph_sdk.models import Project
    from theorem_graph_sdk.render import copy_generic_map

    resources = sdk / "theorem_graph/src/theorem_graph_sdk/resources"
    project = Project("papers", "Papers", "Paper", PROJECT, PAPER, PROJECT + ".Paper")
    repo = REASBOOK.parent
    lean_paths = [p.relative_to(repo).as_posix() for p in sorted(PAPER.rglob("*.lean"))]
    commit = subprocess.check_output(["git", "log", "-1", "--format=%H", "--", *lean_paths],
                                     cwd=repo, text=True).strip()
    subprocess.run(["git", "diff", "--quiet", commit, "--", *lean_paths], cwd=repo, check=True)
    raw = LeanEnvironmentExtractor(resources / "Extract.lean").extract_project(repo, project)[PROJECT]
    items = inventory(raw)
    by_short = defaultdict(list)
    for name in items:
        by_short[name.split(".")[-1]].append(name)
    paper_items = {}
    for short, label in LANDMARKS.items():
        name, = by_short[short]
        paper_items[name] = dict(items[name], label=label)
    identity = dict(id=PROJECT, title="Higher-derivative conjectures of Sendov", kind="papers",
                    branch="v4.32.0", commit=commit, repository="https://github.com/optpku/ReasBook",
                    sourceRoot=project.source_root)
    output = PAPER / "theorem-map"
    for filename, subset in (("data.json", paper_items), ("declarations.json", {**{n: items[n] for n in paper_items}, **items})):
        sections = []
        for i, label in enumerate(sorted({item["section"] for item in subset.values()})):
            color, wash = PALETTE[i % len(PALETTE)]
            sections.append(dict(id=label, label=label, short=label, color=color, wash=wash))
        graph = make_graph(subset, raw, identity, sections, contract_dependencies, clean_title_text)
        if filename == "data.json":
            copy_generic_map(resources / "assets", output, graph)
        else:
            (output / filename).write_text(json.dumps(graph, ensure_ascii=False, indent=2) + "\n")
        print(filename, len(subset), "nodes,", sum(len(i["dependencies"]) for i in graph["items"]), "edges")

    draw_overview(paper_items, raw, output, contract_dependencies)

    # Both views share the SDK renderer and its bundled Graphviz runtime.
    index = output / "index.html"
    html = index.read_text()
    marker = '<div class="index-controls">'
    if html.count(marker) != 1:
        raise ValueError("Unexpected SDK HTML")
    for page, other, label in (("index.html", "declarations.html", "All Lean declarations"),
                               ("declarations.html", "index.html", "Paper results")):
        view = html.replace(marker, marker + f'\n        <a href="./{other}">{label}</a>')
        if page == "declarations.html":
            view = view.replace('<html lang="en">', '<html lang="en" data-map="./declarations.json">')
        (output / page).write_text(view)
    app = output / "app.js"
    script = app.read_text()
    loader = 'fetch("./data.json",'
    if script.count(loader) != 1:
        raise ValueError("Unexpected SDK data loader")
    app.write_text(script.replace(loader, 'fetch(document.documentElement.dataset.map || "./data.json",'))


if __name__ == "__main__":
    main()
