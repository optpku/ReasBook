/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_5
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_5.LevelSet
import Mathlib.Tactic.Recall

open Filter
open scoped Gradient RealInnerProductSpace Topology

section

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {D : Set (EuclideanSpace ℝ (Fin n))}

-- A statement for the inexact algorithm is available as well.
#check @newtonLineSearch_convergence_of_levelHessian

variable (A : NewtonMethodWithLineSearch n f)

-- S-009-L56
#check @_root_.NewtonMethodWithLineSearch.convergence_of_decrease
example (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ z ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f z m)
    (hd : closure (lowerLevelSetOn Set.univ f A.x0) ⊆ D) (he : A.ε = 0)
    (hLineSearch :
      ∃ ηbar > 0, ∀ k : ℕ,
        ηbar * (((-(⟪A.d k, A.g k⟫)) / ‖A.d k‖) ^ (2 : ℕ)) ≤
          f (A k) - f (A (k + 1))) :
    Tendsto (fun k : ℕ ↦ ‖∇ f (A k)‖) atTop (nhds (0 : ℝ)) := by
  exact (A.convergence_of_decrease hD_open hD_convex hC2 hLevelHessian hd he hLineSearch).1

-- S-009-L70
#check @_root_.NewtonMethodWithLineSearch.convergence_of_decrease
example (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ z ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f z m)
    (hd : closure (lowerLevelSetOn Set.univ f A.x0) ⊆ D) (he : A.ε = 0)
    (hLineSearch :
      ∃ ηbar > 0, ∀ k : ℕ,
        ηbar * (((-(⟪A.d k, A.g k⟫)) / ‖A.d k‖) ^ (2 : ℕ)) ≤
          f (A k) - f (A (k + 1))) :
    ∃ xStar : (EuclideanSpace ℝ (Fin n)), Tendsto A atTop (nhds xStar) ∧ IsMinOn f D xStar := by
  obtain ⟨z, ht, _, hm⟩ :=
    (A.convergence_of_decrease hD_open hD_convex hC2 hLevelHessian hd he hLineSearch).2
  exact ⟨z, ht, fun _ _ => (hm z).mpr rfl (Set.mem_univ _)⟩

-- S-009-L83
-- A point compared by IsMinOn need not lie in the domain.
recall _root_.newtonSequence_minimizer_unique {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho : IsOpen D) (hc : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hl : ∀ z ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f z m)
    {y z : (EuclideanSpace ℝ (Fin n))} (hyD : y ∈ D) (hzD : z ∈ D)
    (hy : IsMinOn f D y) (hz : IsMinOn f D z) : y = z

end
