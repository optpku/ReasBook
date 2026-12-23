/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem

namespace EqualityConstrainedProblem

/-- Named access to the existing membership structure. No second instance is installed. -/
abbrev feasibleMembership {n m : ℕ} :
    Membership (LagrangeNewtonPoint n) (EqualityConstrainedProblem n m) :=
  inferInstance

end EqualityConstrainedProblem
