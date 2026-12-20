"""Exercise the public DFP reader using a small paper and its checked source."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from theorem_graph_sdk import GraphRenderError, copy_curated_map
from theorem_graph_sdk.render import curated_counts


class DfpReaderTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.source = root / "Papers/DFP_wolfe_local/theorem-map"
        self.output = root / "site"
        self.edition = self.source / "mp20251218"
        self.edition.mkdir(parents=True)
        for name in ("katex", "juliamono"):
            (self.source / "vendor" / name).mkdir(parents=True)
        for name in ("lean-code.js", "lean-code.css", "proof-navigation.css", "index.html"):
            (self.source / name).touch()
        (self.source / "metadata.json").write_text('{"nodes": 55, "edges": 80}')
        (self.edition / "index.html").write_text(
            '<nav class="proof-navigation">Earlier proofs</nav>'
        )
        (self.edition / "app.js").touch()
        self.project = {
            "id": "DFP_wolfe_local", "title": "DFP", "kind": "papers",
            "branch": "main", "commit": "abc", "sourceRoot": "ReasBook",
            "repository": "https://github.com/optpku/ReasBook",
        }
        self.code = "theorem result : True := by\n  trivial"
        self.lean = self.source.parent / "Example.lean"
        self.lean.write_text("-- introduction\n" + self.code + "\n")
        record = {
            "file": self.lean.relative_to(root).as_posix(), "line": 2, "endLine": 3,
            "sourceSha256": hashlib.sha256(self.lean.read_bytes()).hexdigest(),
            "declaration": "DFPWolfe.MP20251218.result",
        }
        data = {"schemaVersion": 2, "project": {**self.project, "title": "DFP · 20251218"}}
        lean = {**record, "id": "result", "dependencies": []}
        paper = {
            **record, "id": "paper", "label": "Theorem 1", "dependencies": [],
            "leanExcerpts": [{**record, "leanCode": self.code}],
        }
        (self.edition / "data.json").write_text(json.dumps({**data, "items": [lean]}))
        (self.edition / "overview-data.json").write_text(json.dumps({**data, "items": [paper]}))

    def test_numbered_view_and_declarations_use_matching_proofs(self) -> None:
        copy_curated_map(self.source, self.output, project=self.project)
        self.assertEqual(curated_counts(self.source), (1, 0))
        page = (self.output / "index.html").read_text()
        self.assertIn('data-default-view="paper"', page)
        self.assertIn('data-proof-reader="true"', page)
        self.assertIn('src="./lean-code.js"', page)
        self.assertNotIn("Earlier proofs", page)
        data = json.loads((self.output / "data.json").read_text())
        paper = json.loads((self.output / "overview-data.json").read_text())
        self.assertEqual(data["project"]["title"], "DFP")
        self.assertEqual(paper["project"]["title"], "DFP")
        self.assertEqual(data["items"][0]["leanCode"], self.code)
        self.assertEqual(paper["items"][0]["leanExcerpts"][0]["leanCode"], self.code)
        self.assertIn("location.search+location.hash", (self.output / "mp20251218/index.html").read_text())
        self.assertIn("../?view=paper", (self.output / "v21/index.html").read_text())

    def test_source_change_prevents_stale_proof_display(self) -> None:
        self.lean.write_text("-- changed\n" + self.code + "\n")
        with self.assertRaisesRegex(GraphRenderError, "stale DFP source"):
            copy_curated_map(self.source, self.output, project=self.project)

    def test_mismatched_paper_excerpt_is_rejected(self) -> None:
        path = self.edition / "overview-data.json"
        data = json.loads(path.read_text())
        data["items"][0]["leanExcerpts"][0]["leanCode"] = "different proof"
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(GraphRenderError, "stale excerpt"):
            copy_curated_map(self.source, self.output, project=self.project)

    def test_previous_branch_keeps_its_own_reader(self) -> None:
        (self.edition / "overview-data.json").rename(self.edition / "draft.json")
        self.assertEqual(curated_counts(self.source), (55, 80))
