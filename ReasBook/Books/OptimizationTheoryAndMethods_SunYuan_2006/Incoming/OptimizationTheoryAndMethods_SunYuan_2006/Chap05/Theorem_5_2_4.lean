/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_4
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_4.Pair

-- The schedules may also have different tails. A common selector is used
-- to settle ties between exact minima on a ray. No runs with other
-- parameter schedules have to exist.
open BroydenClassParameterIndependence GeneralQuasiNewtonMethod
section
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {A A' : GeneralQuasiNewtonMethod f} {φ φ' : ℕ → ℝ}
local notation "P" => EuclideanSpace ℝ (Fin n)

-- S-033-L156
recall _root_.broydenClassIterate_independent_of_parameters (h : BroydenComparison A A' φ φ') (k : ℕ)
    (hg : A.GeneratedThrough (k + 1)) (hg' : A'.GeneratedThrough (k + 1)) :
    A (k + 1) = A' (k + 1)

-- S-033-L170
recall _root_.broydenClassBfgsMatrix_independent_of_parameters (h : BroydenComparison A A' φ φ') (k : ℕ)
    (hg : A.GeneratedThrough (k + 1)) (hg' : A'.GeneratedThrough (k + 1)) :
    bfgsInverseUpdate (A.matrix k) (broydenStep (E := P) A k) (broydenSecant A.g k) =
      bfgsInverseUpdate (A'.matrix k) (broydenStep A' k) (broydenSecant A'.g k)

end
