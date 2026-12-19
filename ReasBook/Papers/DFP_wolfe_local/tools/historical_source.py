"""Match legacy DFP map anchors against their original Lean source bytes."""
from pathlib import Path


# The attribution migration prepended exactly six lines to files that had
# no opening header. Preserve all other bytes, including existing headers.
ATTRIBUTION = b"""/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

"""


def snapshot_bytes(path: Path) -> bytes:
    return path.read_bytes().removeprefix(ATTRIBUTION)
