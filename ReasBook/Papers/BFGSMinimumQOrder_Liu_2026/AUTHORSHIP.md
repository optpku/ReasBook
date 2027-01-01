# Lean code authorship

Yin Liu ([@Yin-LIU](https://github.com/Yin-LIU)) is responsible for the new Lean code
and adaptations for the smooth and fixed-sextic constructions. Quokka supplied
the identity matrix notation. AI tools also assisted with proof development
and verification.

| Files | Attribution basis |
| ---: | --- |
| 42 | Yin Liu, including the integration of [identity notation](ReasLib/LinearAlgebra/Matrix/IdentityMatrixNotation.lean). |
| 4 | Adaptations by Yin Liu of earlier BFGS sources. The original notices name Chenyi Li, Benqi Liu and Zaiwen Wen. |
| 4 | Chenyi Li and Yin Liu, for the manuscript index, paper root and two public entry points. |
| 1 | Zichen Wang and Yin Liu, for the supporting library index. |
| 4 | Chenyi Li, retained BFGS modules. |
| 2 | Zichen Wang and Chenyi Li, for the line search and rotation modules. |
| 29 | Zichen Wang, supporting analysis and topology modules. |

The counts cover the project directory and the [sibling entry point](../BFGSMinimumQOrder_Liu_2026.lean).
The four adapted modules are [Corollary 12](Book/Corollary_12.lean),
[coordinate embedding](ReasLib/Optimization/BFGS/Embedding.lean),
[smooth interpolation](ReasLib/Optimization/BFGS/Interpolation.lean) and
[two-dimensional realization](ReasLib/Optimization/BFGS/TwoDimensional.lean).

The [previous attribution record](https://github.com/optpku/ReasBook/blob/8b8ff89e87f3c9dce536277023413c029f8aedb8/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/AUTHORSHIP.md)
documents the confirmed BFGS contributor and the file comparison with the
DFP project. Retained files keep those credits and source references.
