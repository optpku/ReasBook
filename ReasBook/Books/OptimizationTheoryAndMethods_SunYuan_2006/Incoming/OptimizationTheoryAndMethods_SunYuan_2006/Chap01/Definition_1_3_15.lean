/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.MonotoneOperator

open scoped InnerProductSpace

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_3_15.lean
Chapter01 Definition 1.3.15 (1). A mapping `F : D → E` is monotone on `D₀ : Set D` when
`⟪F x - F y, (x : E) - y⟫_ℝ ≥ 0` for every `x, y ∈ D₀`.
-/
#check (@_root_.InnerMonotoneOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E},
    (D → E) → Set D → Prop)

#check (@_root_.innerMonotoneOn_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E}
    (F : D → E) (D₀ : Set D),
    InnerMonotoneOn F D₀ ↔
      ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ → ⟪F x - F y, (x : E) - y⟫_ℝ ≥ 0)

/- Chapter01 Definition 1.3.15 (2). A mapping `F : D → E` is strictly monotone on
`D₀ : Set D` when `⟪F x - F y, (x : E) - y⟫_ℝ > 0` for every distinct
`x, y ∈ D₀`. -/
#check (@_root_.InnerStrictMonotoneOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E},
    (D → E) → Set D → Prop)

#check (@_root_.innerStrictMonotoneOn_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E}
    (F : D → E) (D₀ : Set D),
    InnerStrictMonotoneOn F D₀ ↔
      ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ → x ≠ y → ⟪F x - F y, (x : E) - y⟫_ℝ > 0)

/- Chapter01 Definition 1.3.15 (3). A mapping `F : D → E` is uniformly, equivalently strongly,
monotone on `D₀ : Set D` when there exists `c > 0` such that
`⟪F x - F y, (x : E) - y⟫_ℝ ≥ c * ‖(x : E) - y‖ ^ 2` for every
`x, y ∈ D₀`. -/
#check (@_root_.InnerStrongMonotoneOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E},
    (D → E) → Set D → Prop)

#check (@_root_.InnerStrongMonotoneOn.innerMonotoneOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E}
    {D₀ : Set D} {F : D → E},
    InnerStrongMonotoneOn F D₀ → InnerMonotoneOn F D₀)

#check (@_root_.innerStrongMonotoneOn_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E}
    (F : D → E) (D₀ : Set D),
    InnerStrongMonotoneOn F D₀ ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ →
          ⟪F x - F y, (x : E) - y⟫_ℝ ≥ c * ‖(x : E) - y‖ ^ (2 : ℕ))
