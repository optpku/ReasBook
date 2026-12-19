/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import ReasLib.Optimization.EstimatingSequence

open AffineMap

universe u

export ReasLib.Optimization (estimatingWeight)

#check (_root_.ReasLib.Optimization.estimatingWeight : (ℕ → ℝ) → ℕ → ℝ)

#check (_root_.ReasLib.Optimization.estimatingWeight_eq_prod :
  ∀ (α : ℕ → ℝ) (k : ℕ),
    estimatingWeight α k = Finset.prod (Finset.range k) (fun i ↦ (1 - α i)))

section

variable {E : Type u} [NormedAddCommGroup E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_19.lean
Theorem 2.19 bounds the objective gap using the finite-stage estimating-sequence upper model
with quadratic initialization. The weights start at one and follow
`λₖ₊₁ = (1 - αₖ) λₖ`, so they are finite products of the update factors. -/
#check (_root_.estimating_sequence_suboptimality_le :
  ∀ (f : E → ℝ)
    (x : ℕ → E)
    (φ : ℕ → E → ℝ)
    (φStar : ℕ → ℝ)
    (α : ℕ → ℝ)
    (xStar : E),
    IsMinOn f Set.univ xStar → ∀ (γ0 : ℝ),
    (∀ k : ℕ, f (x k) ≤ φStar k) →
    (∀ k : ℕ, IsLeast (Set.range (φ k)) (φStar k)) →
    (∀ k : ℕ, φ k ≤ lineMap f (φ 0) (estimatingWeight α k)) →
    φ 0 = quadraticallyRegularizedObjective (fun _ ↦ f (x 0)) γ0 (x 0) →
    ∀ (k : ℕ),
    f (x k) - f xStar ≤
      estimatingWeight α k *
        (f (x 0) - f xStar + (γ0 / 2) * ‖x 0 - xStar‖ ^ (2 : ℕ)))

end
