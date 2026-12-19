/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_7
import ReasLib.Analysis.Convex.CrossPolytopeBall

open scoped BigOperators

/- Membership in the closed coordinate ℓ₁ ball is expressed by the sum of the coordinate
absolute values of the displacement from the center. Each signed standard-basis vertex
has ℓ₁ distance equal to the radius. At positive radius, the positive and negative parts
of the displacement give the signed coordinates, and the unused weight can be split
between a pair of opposite vertices. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_7.lean
Proposition 3.7. For `0 < n` and `r ≥ 0`, the closed `ℓ₁`-ball centered at `x₀` in `ℝⁿ`
is the convex hull of the signed standard-basis vertices `x₀ ± r eᵢ`. -/
#check (_root_.EuclideanSpace.l1ClosedBall_eq_convexHull_signedBasis :
  ∀ {n : ℕ} (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r),
    (EuclideanSpace.l1Seminorm n).closedBall x₀ r =
      convexHull ℝ
        (Set.range (fun i : Fin n ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ)) ∪
          Set.range (fun i : Fin n ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ))))

#check (_root_.EuclideanSpace.mem_l1ClosedBall_iff_sum_norm_sub_le :
  ∀ {n : ℕ} (x₀ x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
    x ∈ (EuclideanSpace.l1Seminorm n).closedBall x₀ r ↔
      ∑ i, ‖(x - x₀) i‖ ≤ r)

#check (_root_.EuclideanSpace.signedBasis_mem_l1ClosedBall :
  ∀ {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r) (i : Fin n),
    x₀ + r • EuclideanSpace.single i (1 : ℝ) ∈ (EuclideanSpace.l1Seminorm n).closedBall x₀ r ∧
      x₀ - r • EuclideanSpace.single i (1 : ℝ) ∈ (EuclideanSpace.l1Seminorm n).closedBall x₀ r)

#check (_root_.EuclideanSpace.mem_l1ClosedBall_zero_iff :
  ∀ {n : ℕ} (x₀ x : EuclideanSpace ℝ (Fin n)),
    x ∈ (EuclideanSpace.l1Seminorm n).closedBall x₀ 0 ↔ x = x₀)

#check (_root_.EuclideanSpace.exists_signedBasis_weights_of_mem_l1ClosedBall :
  ∀ {n : ℕ} (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hr_pos : 0 < r)
    (hx : x ∈ (EuclideanSpace.l1Seminorm n).closedBall x₀ r),
    ∃ w : (Fin n ⊕ Fin n) → ℝ,
      (∀ s, 0 ≤ w s) ∧
      (∑ s, w s = 1) ∧
      (∀ s,
        Sum.elim (fun i ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ))
            (fun i ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ)) s ∈
          Set.range (fun i : Fin n ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ)) ∪
            Set.range (fun i : Fin n ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ))) ∧
      (∑ s, w s • Sum.elim (fun i ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ))
        (fun i ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ)) s = x))
