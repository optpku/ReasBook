"""Match legacy DFP map anchors against their original Lean source bytes."""
from functools import lru_cache
from pathlib import Path
import subprocess


# The attribution migration prepended exactly six lines to files that had
# no opening header. Preserve all other bytes, including existing headers.
ATTRIBUTION = b"""/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

"""


# Proof paths in the archived graph predate the module reorganization.
# Use its immutable source tree, including the original attribution headers.
SNAPSHOT = "4274e5012e2a9ba57ab6b2fba7eccf94797ecda1"
PAPER = Path(__file__).resolve().parents[1]
SNAPSHOT_ROOT = Path("ReasBook/Papers/DFP_wolfe_local")


@lru_cache(maxsize=None)
def historical_bytes(path: Path) -> bytes:
    relative = path.resolve().relative_to(PAPER)
    name = (SNAPSHOT_ROOT / relative).as_posix()
    return subprocess.check_output(["git", "show", f"{SNAPSHOT}:{name}"], cwd=PAPER)


def snapshot_bytes(path: Path) -> bytes:
    return historical_bytes(path).removeprefix(ATTRIBUTION)
