/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import ReasLib.Optimization.LineSearch.DescentDirection

section Chapter08Definition82Extra1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Chapter08 Definition 8.2-extra-1 is a bridge/view: the source uses the set of all descent
directions at a point, while the project already owns the underlying notion through
`IsDescentDirectionAt`. This file keeps the source-facing set-valued presentation and derives it
from that owner instead of duplicating the gradient-pairing predicate. -/

#check @_root_.descentDirections

#check @_root_.mem_descentDirections_iff

end Chapter08Definition82Extra1
