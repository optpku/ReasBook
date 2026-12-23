/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Normed.RelativeError
import ReasLib.Analysis.InnerProductSpace.RelativeError

open scoped InnerProductSpace

/-
Domain sampling for this item:
- primary domain: real inner-product-space norm/angle inequalities;
- sampled canonical declarations in this domain:
  `real_inner_self_eq_norm_sq`,
  `inner_sub_left`,
  `inner_sub_right`,
  `real_inner_le_norm`;
- best owner abstraction: the real inner product on an arbitrary real inner product space;
- primitive data here: vectors `u v` together with the norm-control hypotheses;
- derived API here: the `ℝ^n`/`dotProduct` presentation, obtained by specializing to
  `EuclideanSpace ℝ (Fin n)`.

The public surface is therefore the intrinsic real inner product `⟪u, v⟫_ℝ`; the Euclidean
`dotProduct` model is only a specialization bridge and not the owner layer of this file.
-/

section

variable {E : Type*} [NormedAddCommGroup E]

#check (_root_.abs_one_sub_norm_div_norm_le_of_norm_sub_le :
    ∀ (u v : E) (hu : u ≠ 0) (α : ℝ) (hclose : ‖u - v‖ ≤ α * ‖u‖),
      |1 - ‖v‖ / ‖u‖| ≤ α)

variable [InnerProductSpace ℝ E]

/- In a real inner-product space,
`⟪x, x⟫_ℝ = ‖x‖ ^ 2`. -/
#check (_root_.real_inner_self_eq_norm_sq :
    ∀ (x : E), ⟪x, x⟫_ℝ = ‖x‖ ^ (2 : ℕ))

/- The real inner product is symmetric. -/
#check (_root_.real_inner_comm :
    ∀ (x y : E), ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ)

/- The real inner product is bounded by the product of norms. -/
#check (_root_.abs_real_inner_le_norm :
    ∀ (x y : E), |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖)

/- `⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖`. -/
#check (_root_.real_inner_le_norm :
    ∀ (x y : E), ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖)

/- The normalized real inner product has absolute value at
most `1`. -/
#check (_root_.abs_real_inner_div_norm_mul_norm_le_one :
    ∀ (x y : E),
      |⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)| ≤ 1)

/- The squared norm of `x - y` expands by the real inner
product identity. -/
#check (_root_.norm_sub_sq_real :
    ∀ (x y : E),
      ‖x - y‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ (2 : ℕ))

#check (_root_.InnerProductSpace.real_inner_pos_of_norm_sub_le :
    ∀ (u v : E) (hu : u ≠ 0) (α : ℝ) (hα : α < 1) (hclose : ‖u - v‖ ≤ α * ‖u‖),
      0 < ⟪u, v⟫_ℝ)

#check (_root_.InnerProductSpace.normalized_inner_defect_le_norm_sub_ratio_sq :
    ∀ (u v : E) (hu : u ≠ 0) (hv : v ≠ 0),
      1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ (2 : ℕ) ≤ (‖u - v‖ / ‖u‖) ^ (2 : ℕ))

#check (_root_.InnerProductSpace.one_sub_sq_normalized_inner_le_of_norm_sub_le :
    ∀ (u v : E) (hu : u ≠ 0) (α : ℝ) (hclose : ‖u - v‖ ≤ α * ‖u‖),
      1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ (2 : ℕ) ≤ α ^ (2 : ℕ))

#check (_root_.InnerProductSpace.norm_sub_sq_eq_norm_gap_sq_add_angle_term :
    ∀ (u v : E) (hu : u ≠ 0) (hv : v ≠ 0),
      ‖u - v‖ ^ (2 : ℕ) =
        (‖u‖ - ‖v‖) ^ (2 : ℕ) + 2 * ‖u‖ * ‖v‖ * (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Lemma_5_4_5.lean
Chapter05 Lemma 5.4.5 (4). The positive real inner product and the two inequalities
in (5.4.17) imply the relative-distance bound with factor 3. -/
#check (_root_.InnerProductSpace.norm_sub_le_three_mul_of_inner_pos_and_controls :
    ∀ (u v : E) (α : ℝ) (hpos : 0 < ⟪u, v⟫_ℝ)
      (hnorm : |1 - ‖v‖ / ‖u‖| ≤ α)
      (hangle : 1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ (2 : ℕ) ≤ α ^ (2 : ℕ)),
      ‖u - v‖ ≤ (3 * α) * ‖u‖)

end
