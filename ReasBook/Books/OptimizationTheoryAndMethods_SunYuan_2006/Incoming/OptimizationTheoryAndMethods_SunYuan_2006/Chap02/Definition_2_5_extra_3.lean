/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Data.Real.Basic
import ReasLib.Optimization.LineSearch.Wolfe

-- Semantic recall: `lean_leansearch` did not surface a dedicated mathlib owner for
-- Wolfe-Powell line-search rules, so this item records the weak and strong
-- one-dimensional acceptance predicates directly.

/- Admissible Wolfe-Powell parameters satisfy `0 < ρ < σ < 1`. -/
#check (_root_.WolfePowellParameters : ℝ → ℝ → Prop)

#check (_root_.wolfePowellParameters_iff :
  ∀ {ρ σ : ℝ}, WolfePowellParameters ρ σ ↔ 0 < ρ ∧ ρ < σ ∧ σ < 1)

/- The one-dimensional Wolfe-Powell rule requires a positive steplength,
sufficient decrease and the curvature inequality `σ * φ' 0 ≤ φ' α`. -/
#check (_root_.WolfePowellCondition : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop)

#check (_root_.wolfePowellCondition_iff :
  ∀ {φ φ' : ℝ → ℝ} {ρ σ α : ℝ},
    WolfePowellCondition φ φ' ρ σ α ↔
      WolfePowellParameters ρ σ ∧
        0 < α ∧
        φ α ≤ φ 0 + ρ * α * φ' 0 ∧
        σ * φ' 0 ≤ φ' α)

/- The strong Wolfe-Powell rule requires a positive steplength, Armijo
sufficient decrease and the signed curvature bound `|φ' α| ≤ -σ * φ' 0`. -/
#check (_root_.StrongWolfeCondition : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop)

#check (_root_.StrongWolfeCondition.iff :
  ∀ {φ φ' : ℝ → ℝ} {ρ σ α : ℝ},
    StrongWolfeCondition φ φ' ρ σ α ↔
      WolfePowellParameters ρ σ ∧
        0 < α ∧
        φ α ≤ φ 0 + ρ * α * φ' 0 ∧
        |φ' α| ≤ -σ * φ' 0)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_5_extra_3.lean
Chapter02 Definition 2.5-extra-3. When the initial slope is nonpositive, the
strong Wolfe-Powell inequality is equivalently written as
`|φ' α| ≤ σ * |φ' 0|`. -/
#check (_root_.StrongWolfeCondition.iff_abs :
  ∀ {φ φ' : ℝ → ℝ} {ρ σ α : ℝ} (h_nonpos : φ' 0 ≤ 0),
    StrongWolfeCondition φ φ' ρ σ α ↔
      WolfePowellParameters ρ σ ∧
        0 < α ∧
        φ α ≤ φ 0 + ρ * α * φ' 0 ∧
        |φ' α| ≤ σ * |φ' 0|)
