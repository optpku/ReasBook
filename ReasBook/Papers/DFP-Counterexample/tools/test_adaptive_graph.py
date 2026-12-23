"""Check the adaptive polar manuscript, Lean dependency graph and reading routes."""
from graphlib import TopologicalSorter
import hashlib
import json
import unittest

from generate_adaptive_graph import DIGEST, EVIDENCE, PREFIX, RESULTS, ROOT


class AdaptiveGraphTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = ROOT / "theorem-map/adaptive"
        cls.lean = json.loads((folder / "data.json").read_text())
        cls.paper = json.loads((folder / "overview-data.json").read_text())
        cls.meta = json.loads((folder / "metadata.json").read_text())

    def test_reader_equations(self):
        equations = self.paper["equations"]
        self.assertEqual(set(equations), {str(n) for n in (*range(1, 10), 11, 12, 13, 26)} | {"level"})
        self.assertIn(r"\mathcal L_0", equations["level"]["tex"])
        self.assertIn(r"\delta_{2j}", equations["13"]["tex"])
        for entry in equations.values():
            self.assertIn('<math ', entry["html"])
            self.assertNotIn("katex-error", entry["html"])

    def test_dags_and_witnesses(self):
        for payload, counts in ((self.lean, (313, 651)), (self.paper, (9, 13))):
            self.assertEqual(payload["generation"]["manuscriptSha256"], DIGEST)
            items = {x["id"]: x for x in payload["items"]}
            refs = {key: item["dependencies"] for key, item in items.items()}
            self.assertEqual(set(TopologicalSorter(refs).static_order()), set(items))
            edges = {(s, t) for t, deps in refs.items() for s in deps}
            self.assertEqual((len(items), len(edges)), counts)
            self.assertEqual(edges, {(e["source"], e["target"]) for e in payload["edgeWitnesses"]})
        for edge in self.lean["edgeWitnesses"]:
            self.assertEqual(edge["path"][0], PREFIX + edge["target"])
            self.assertEqual(edge["path"][-1], PREFIX + edge["source"])
        self.assertEqual(len(self.paper["edgeWitnesses"]), len(EVIDENCE))

    def test_numbered_results_and_lean_proofs(self):
        by_name = {item["declaration"]: item for item in self.lean["items"]}
        for item in by_name.values():
            src = (ROOT.parents[1] / item["file"]).read_bytes()
            self.assertEqual(hashlib.sha256(src).hexdigest(), item["sourceSha256"])
            line = src.decode().splitlines()[item["line"] - 1]
            self.assertIn(line.split()[1], item["declaration"])
        formulas = 0
        for n, (row, (key, _, names)) in enumerate(zip(self.paper["items"], RESULTS, strict=True), 1):
            self.assertEqual(row["label"], f"{row['type']} {n}")
            self.assertEqual(row["texLabel"], key)
            self.assertEqual(hashlib.sha256(row["statement"].encode()).hexdigest(), row["statementSha256"])
            self.assertIn("<math ", row["statementHtml"])
            self.assertNotIn("katex-error", row["statementHtml"])
            formulas += row["statementHtml"].count("<math ")
            for code, name in zip(row["leanExcerpts"], names, strict=True):
                item = by_name[PREFIX + name]
                self.assertEqual(code["declaration"], item["declaration"])
                src = (ROOT.parents[1] / item["file"]).read_text().splitlines()
                exact = "\n".join(src[item["line"] - 1:item["endLine"]])
                self.assertEqual(code["leanCode"], exact)
        self.assertEqual(formulas, self.meta["formulaCount"])
        self.assertEqual(formulas, 101)

    def test_fixed_continuation(self):
        lemma = self.paper["items"][3]
        self.assertEqual(lemma["texLabel"], "lem:fixed-continuation")
        self.assertEqual(lemma["statementSource"]["manuscript"], "main(3).tex")
        self.assertIn("$c_1=1/2$ and $c_2=3/2$", lemma["statement"])
        self.assertEqual(lemma["statement"].count(r"10\sqrt{\tau_j}+O(\tau_j)"), 2)
        self.assertIn(r"\dfrac{35}3\tau_j^{3/2}+O(\tau_j^2)", lemma["statement"])
        self.assertIn(r"$Z_{2j}$ holds for $j\ge1$", lemma["statement"])
        self.assertIn(r"$Z_{2j+1}$ and $\tau_j$ hold for $j\ge0$", lemma["statement"])
        self.assertEqual(lemma["declaration"], PREFIX + "concreteEntryContinuation")
        theorem = next(item for item in self.lean["items"] if item["declaration"] == lemma["declaration"])
        self.assertIn("WorkedCycle.nextBoundary", theorem["dependencies"])
        self.assertIn("Reference.scaleRatioDerivative", theorem["dependencies"])

    def test_navigation_and_manifest(self):
        modules = json.loads((ROOT / "tools/verso_modules.json").read_text())["modules"]
        latest = {m["module"] for m in modules if m["slug"].startswith("adaptive-")}
        expected = {".".join(f.relative_to(ROOT).with_suffix("").parts)
                    for f in (ROOT / "DFPWolfe/AdaptivePolar").rglob("*.lean")}
        self.assertEqual(latest, expected)
        self.assertEqual(len(latest), 17)
        self.assertEqual(len(modules), len(expected))
        self.assertEqual(self.paper["items"][3]["id"], "lemma-4")
        for payload in (self.paper, self.lean, modules, self.meta):
            self.assertNotRegex(json.dumps(payload), r"(?i)mp\d{8}|\b20\d{6}\b|\bV\d{2}\b")
        page = (ROOT / "theorem-map/adaptive/index.html").read_text()
        self.assertIn("?view=paper", page)
        self.assertNotRegex(page, r"(?i)mp\d+|archive|snapshot")
