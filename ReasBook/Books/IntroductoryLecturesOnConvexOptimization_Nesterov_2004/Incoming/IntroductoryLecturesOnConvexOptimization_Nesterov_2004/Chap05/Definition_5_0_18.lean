/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_2_3
import ReasLib.Analysis.Convex.PartialInfimum

universe u v

open scoped ConvexAnalysis

/- The Chapter 3 infimal projection `partialInfProjection domΦ (Real.toEReal ∘ Φ)`
takes the fiberwise infimum in `EReal` of the partial objective `Φ : E₁ × E₂ → ℝ`
over feasible pairs in `domΦ`. The real-valued view is `extendedRealRealPart`,
also used in Chapter 3, restricted here to the finite-value domain `dom` of the projection. -/
#check (_root_.partialInfProjection : ∀ {E₁ : Type u} {E₂ : Type v},
    Set (E₁ × E₂) → (E₁ × E₂ → EReal) → E₁ → EReal)

#check (_root_.partialInfProjection_eq_sInf : ∀ {E₁ : Type u} {E₂ : Type v}
    {domΦ : Set (E₁ × E₂)} {Φ : E₁ × E₂ → EReal} {x : E₁},
    partialInfProjection domΦ Φ x = sInf (Φ '' {z : E₁ × E₂ | z ∈ domΦ ∧ z.1 = x}))

#check (_root_.extendedRealRealPart : ∀ {E₁ : Type u}, (E₁ → EReal) → E₁ → ℝ)

section

variable {E₁ : Type u} {E₂ : Type v}
variable (domΦ : Set (E₁ × E₂)) (Φ : E₁ × E₂ → ℝ)

#check (dom (partialInfProjection domΦ (Real.toEReal ∘ Φ)) : Set E₁)

#check (extendedRealRealPart (partialInfProjection domΦ (Real.toEReal ∘ Φ)) : E₁ → ℝ)

end

#check (_root_.extendedRealRealPart_partialInfProjection_eq_sInf :
    ∀ {E₁ : Type u} {E₂ : Type v} {domΦ : Set (E₁ × E₂)} {Φ : E₁ × E₂ → ℝ} {x : E₁}
    (hx : x ∈ dom (partialInfProjection domΦ (Real.toEReal ∘ Φ))),
    extendedRealRealPart (partialInfProjection domΦ (Real.toEReal ∘ Φ)) x =
      sInf (Φ '' {z : E₁ × E₂ | z ∈ domΦ ∧ z.1 = x}))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_18.lean
Definition 5.0.18. On the finite-value domain of the Chapter 3 infimal projection, the real
part of the partial-minimization value function at `x` is the infimum of `Φ (x, y)` over
the feasible second-coordinate fiber `{y | (x, y) ∈ domΦ}`. -/
#check (_root_.partialInfProjection_realPart_eq_sInf_slice :
    ∀ {E₁ : Type u} {E₂ : Type v} {domΦ : Set (E₁ × E₂)} {Φ : E₁ × E₂ → ℝ} {x : E₁}
    (hx : x ∈ dom (partialInfProjection domΦ (Real.toEReal ∘ Φ))),
    extendedRealRealPart (partialInfProjection domΦ (Real.toEReal ∘ Φ)) x =
      sInf ((fun y : E₂ ↦ Φ (x, y)) '' {y | (x, y) ∈ domΦ}))
