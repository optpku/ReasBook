/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_4

open Filter
open scoped Gradient RealInnerProductSpace Topology

section

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {D : Set (EuclideanSpace ℝ (Fin n))}

-- S-008-L135
-- As in (3.2.12), the lower bound is available for each choice of initial
-- point. The subsequence hypothesis needs no extra level membership premise.
theorem dampedNewton_accumulationPoint_isMinOn_of_eventually_mem_lowerLevelSetOn
    (A : NewtonMethodWithLineSearch n f)
    (ho : IsOpen D) (hc : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hl : ∀ z ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f z m)
    (hd : lowerLevelSetOn Set.univ f A.x0 ⊆ D) (he : A.ε = 0)
    (hr : A.DoesNotTerminate)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hx : xStar ∈ D) (hφ : StrictMono φ)
    (ht : Tendsto (A ∘ φ) atTop (𝓝 xStar)) :
    IsMinOn f D xStar :=
  dampedNewton_accumulationPoint_isMinOn A
    (hd (self_mem_lowerLevelSetOn _ _ (Set.mem_univ _))) ho hc hf hl hd he hr hx hφ ht

end
