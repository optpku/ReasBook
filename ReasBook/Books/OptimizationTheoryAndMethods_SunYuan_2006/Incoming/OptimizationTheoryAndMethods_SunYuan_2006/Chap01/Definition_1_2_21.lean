/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Normed.DirectionalContinuity

-- Semantic recall checked: mathlib's canonical owner notions here are `ContinuousWithinAt`,
-- `UpperSemicontinuousWithinAt`, and `LowerSemicontinuousWithinAt`. The source's directional
-- variants are the corresponding one-dimensional within-set properties along every line
-- `t ↦ x + t • d` inside `D`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_21.lean
Definition 1.2.21 (1). `F : D ⊆ ℝⁿ → ℝᵐ` is directionally hemi-continuous at `x ∈ D` when its restriction to
every line through `x` is continuous at `0` within the parameters that stay in `D`.
-/
#check (_root_.DirectionalHemicontinuousWithinAt :
  ∀ {n m : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) → Prop)

#check (_root_.directionalHemicontinuousWithinAt_iff :
  ∀ {n m : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)),
    DirectionalHemicontinuousWithinAt D F x ↔
      x ∈ D ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ∀ ε > 0,
          ∃ δ > 0, ∀ t : ℝ, |t| < δ → x + t • d ∈ D → ‖F (x + t • d) - F x‖ < ε)

/-
Definition 1.2.21 (2). `F : D ⊆ ℝⁿ → ℝᵐ` is upper hemi-continuous at `x ∈ D` if every direction admits
directional `ε`–`δ` control with `F (x + t • d) i < F x i + ε` simultaneously for all
coordinates at sufficiently small admissible `t`.
-/
#check (_root_.UpperDirectionalSemicontinuousWithinAt :
  ∀ {n m : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) → Prop)

#check (_root_.upperDirectionalSemicontinuousWithinAt_iff :
  ∀ {n m : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)),
    UpperDirectionalSemicontinuousWithinAt D F x ↔
      x ∈ D ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ∀ ε > 0,
          ∃ δ > 0, ∀ t : ℝ, |t| < δ → x + t • d ∈ D →
            ∀ i : Fin m, F (x + t • d) i < F x i + ε)

/-
Definition 1.2.21 (3). `F : D ⊆ ℝⁿ → ℝᵐ` is lower hemi-continuous at `x ∈ D` if every direction admits
directional `ε`–`δ` control with `F x i - ε < F (x + t • d) i` simultaneously for all
coordinates at sufficiently small admissible `t`.
-/
#check (_root_.LowerDirectionalSemicontinuousWithinAt :
  ∀ {n m : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) → Prop)

#check (_root_.lowerDirectionalSemicontinuousWithinAt_iff :
  ∀ {n m : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)),
    LowerDirectionalSemicontinuousWithinAt D F x ↔
      x ∈ D ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ∀ ε > 0,
          ∃ δ > 0, ∀ t : ℝ, |t| < δ → x + t • d ∈ D →
            ∀ i : Fin m, F x i - ε < F (x + t • d) i)
