/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.OriginalWolfe
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_24

namespace SunYuan.HalfStep

/-- The old lemma in the exact-search file itself made no exact-search assumption. -/
theorem not_restrictedBroyden_localWolfeClosingFrontier_local : ¬ Closing :=
  not_restrictedBroyden_localWolfeClosingFrontierLocal

end SunYuan.HalfStep
