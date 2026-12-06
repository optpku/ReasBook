from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "pages"))
sys.path.insert(0, str(ROOT / "sdk" / "common" / "src"))

from assemble import write_route_aliases  # noqa: E402


class PageAssemblyTests(unittest.TestCase):
    def test_missing_book_overview_alias_redirects_to_book_home(self) -> None:
        with tempfile.TemporaryDirectory() as temporary_directory:
            root = Path(temporary_directory) / "versions" / "v4.30.0"
            book_home = root / "books" / "demo"
            book_home.mkdir(parents=True)
            (book_home / "index.html").write_text("book home", encoding="utf-8")

            write_route_aliases(root, {"kind": "books", "slug": "demo"})

            overview = book_home / "book" / "index.html"
            self.assertTrue(overview.is_file())
            self.assertIn('content="0; url=../"', overview.read_text(encoding="utf-8"))
            self.assertEqual((overview.parent / "../index.html").resolve(), book_home.resolve() / "index.html")


if __name__ == "__main__":
    unittest.main()
