/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_3
import ReasLib.Order.Unimodal

-- Semantic recall: `lean_leansearch` surfaced `StrictAntiOn` and
-- `StrictMonoOn` as the canonical mathlib interval-monotonicity predicates.
-- Following the owner introduced in `Chapter02 Definition 2.1.3`, this
-- item bridges the turning-point order condition to `unimodalOn`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_1_4.lean
Chapter02 Definition 2.1.4. If there exists
`αStar : Set.Icc a b` satisfying `TurningPointOrderCondition φ a b αStar`,
then `φ` is unimodal on `Set.Icc a b`. -/
#check (@_root_.unimodalOn.of_exists_turningPointOrderCondition ℝ ℝ inferInstance inferInstance :
  ∀ {φ : ℝ → ℝ} {a b : ℝ},
    (∃ αStar : Set.Icc a b, TurningPointOrderCondition φ a b αStar) → unimodalOn φ a b)

/- A candidate turning point whose values strictly decrease up to it and
strictly increase from it on `Set.Icc a b`. -/
#check (@_root_.TurningPointOrderCondition ℝ ℝ inferInstance inferInstance :
  (φ : ℝ → ℝ) → (a b : ℝ) → Set.Icc a b → Prop)

#check (@_root_.TurningPointOrderCondition.mk ℝ ℝ inferInstance inferInstance :
  ∀ {φ : ℝ → ℝ} {a b : ℝ} {αStar : Set.Icc a b},
    (∀ ⦃α₁ α₂ : ℝ⦄, α₁ ∈ Set.Icc a b → α₂ ∈ Set.Icc a b →
      α₁ < α₂ → α₂ ≤ αStar → φ α₁ > φ α₂) →
    (∀ ⦃α₁ α₂ : ℝ⦄, α₁ ∈ Set.Icc a b → α₂ ∈ Set.Icc a b →
      α₁ < α₂ → αStar ≤ α₁ → φ α₁ < φ α₂) →
    TurningPointOrderCondition φ a b αStar)

#check (@_root_.TurningPointOrderCondition.left_of_lt ℝ ℝ inferInstance inferInstance :
  ∀ {φ : ℝ → ℝ} {a b : ℝ} {αStar : Set.Icc a b},
    TurningPointOrderCondition φ a b αStar →
    ∀ ⦃α₁ α₂ : ℝ⦄, α₁ ∈ Set.Icc a b → α₂ ∈ Set.Icc a b →
      α₁ < α₂ → α₂ ≤ αStar → φ α₁ > φ α₂)

#check (@_root_.TurningPointOrderCondition.right_of_lt ℝ ℝ inferInstance inferInstance :
  ∀ {φ : ℝ → ℝ} {a b : ℝ} {αStar : Set.Icc a b},
    TurningPointOrderCondition φ a b αStar →
    ∀ ⦃α₁ α₂ : ℝ⦄, α₁ ∈ Set.Icc a b → α₂ ∈ Set.Icc a b →
      α₁ < α₂ → αStar ≤ α₁ → φ α₁ < φ α₂)

#check (@_root_.TurningPointOrderCondition.strictAntiOn ℝ ℝ inferInstance inferInstance :
  ∀ {φ : ℝ → ℝ} {a b : ℝ} {αStar : Set.Icc a b},
    TurningPointOrderCondition φ a b αStar → StrictAntiOn φ (Set.Icc a αStar))

#check (@_root_.TurningPointOrderCondition.strictMonoOn ℝ ℝ inferInstance inferInstance :
  ∀ {φ : ℝ → ℝ} {a b : ℝ} {αStar : Set.Icc a b},
    TurningPointOrderCondition φ a b αStar → StrictMonoOn φ (Set.Icc αStar b))

/- A stronger unique-existence hypothesis still implies unimodality through
`unimodalOn.of_exists_turningPointOrderCondition`. If there exists a unique
`αStar : Set.Icc a b` satisfying `TurningPointOrderCondition φ a b αStar`,
then `φ` is unimodal on `Set.Icc a b`. -/
#check (@_root_.unimodalOn.of_existsUnique_turningPointOrderCondition ℝ ℝ inferInstance inferInstance :
  ∀ {φ : ℝ → ℝ} {a b : ℝ},
    (∃! αStar : Set.Icc a b, TurningPointOrderCondition φ a b αStar) → unimodalOn φ a b)
