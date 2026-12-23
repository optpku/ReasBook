/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_8
import ReasLib.Analysis.Convex.Conjugate.WithTopSubdifferential

open scoped ConvexAnalysis WithTopConvexAnalysis

universe u

private theorem finite_domain_eq_extendedRealEffectiveDomain {X : Type u} (g : X → EReal) :
    finite_domain g = Nesterov.extendedRealEffectiveDomain g :=
  Set.ext fun x ↦
    (mem_finite_domain_iff (f := g) (x := x)).trans
      (mem_extendedRealEffectiveDomain_iff (f := g) (x := x)).symm

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → WithTop ℝ} {x : E}

/-- If `f` has a finite value somewhere, the Fenchel-bidual supremum may be restricted to the
chapter's effective domain of the Fenchel dual. -/
theorem fenchelBidual_apply_eq_sSup_image_dom_of_dom_nonempty
    (hdom : (dom f).Nonempty) (x : E) :
    (f⋆⋆) x =
      sSup ((fun s : E ↦ (inner ℝ s x : EReal) - (f⋆) s) '' dom (f⋆)) := by
  rw [← finite_domain_eq_extendedRealEffectiveDomain (f⋆)]
  exact fenchelBidual_apply_eq_sSup_image_finite_domain_of_dom_nonempty hdom x

/-- Every subgradient at `x` belongs to the chapter's effective domain of the Fenchel dual. -/
theorem subdifferential_subset_dom_fenchelDual :
    ∂ f(x) ⊆ dom (f⋆) := by
  rw [← finite_domain_eq_extendedRealEffectiveDomain (f⋆)]
  exact subdifferential_subset_finite_domain_fenchelDual

end

/- The Fenchel bidual `f⋆⋆` is the second Fenchel conjugate of an
`ℝ ∪ {+∞}`-valued function on a real inner-product space, with both conjugations
evaluated on the space itself via the inner product. -/
#check (@_root_.fenchelBidual :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E → WithTop ℝ) → E → EReal)

#check (@_root_.fenchelBidual_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → WithTop ℝ) (x : E),
    (f⋆⋆) x = ⨆ s : E, (inner ℝ s x : EReal) - (f⋆) s)

#check (_root_.withTopToEReal_eq_coe_withTopRealPart_of_mem_dom :
  ∀ {X : Type u} {f : X → WithTop ℝ} {y : X},
    y ∈ dom f → withTopToEReal (f y) = (withTopRealPart f y : EReal))

#check (_root_.withTopToEReal_ne_top_of_mem_dom :
  ∀ {X : Type u} {f : X → WithTop ℝ} {y : X},
    y ∈ dom f → withTopToEReal (f y) ≠ ⊤)

#check (_root_.withTopToEReal_ne_bot_of_mem_dom :
  ∀ {X : Type u} {f : X → WithTop ℝ} {y : X},
    y ∈ dom f → withTopToEReal (f y) ≠ ⊥)

#check (@_root_.fenchelDual_lower_bound_of_mem_dom :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {s y : E},
    y ∈ dom f → (inner ℝ s y : EReal) - withTopToEReal (f y) ≤ (f⋆) s)

#check (@_root_.fenchelDual_ne_bot_of_mem_dom :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {s y : E},
    y ∈ dom f → (f⋆) s ≠ ⊥)

#check (@_root_.fenchelBidual_apply_eq_sSup_image_finite_domain_of_dom_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ}, (dom f).Nonempty → ∀ x : E,
    (f⋆⋆) x = sSup ((fun s : E ↦ (inner ℝ s x : EReal) - (f⋆) s) '' finite_domain (f⋆)))

#check (@_root_.fenchelBidual_apply_eq_sSup_image_dom_of_dom_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ}, (dom f).Nonempty → ∀ x : E,
    (f⋆⋆) x = sSup ((fun s : E ↦ (inner ℝ s x : EReal) - (f⋆) s) '' dom (f⋆)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_5_2.lean
Theorem 3.1.5.2 (1): for every `x ∈ dom f`, the Fenchel bidual is bounded above by
the original value `f x`. -/
#check (@_root_.fenchelBidual_le_of_mem_dom :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x : E},
    x ∈ dom f → (f⋆⋆) x ≤ withTopToEReal (f x))

/- Theorem 3.1.5.2 (2): every subgradient at `x` belongs to the effective domain of the
Fenchel dual. -/
#check (@_root_.subdifferential_subset_finite_domain_fenchelDual :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x : E},
    ∂ f(x) ⊆ finite_domain (f⋆))

#check (@_root_.subdifferential_subset_dom_fenchelDual :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x : E},
    ∂ f(x) ⊆ dom (f⋆))

/- Theorem 3.1.5.2 (3): if the subdifferential at `x` is nonempty, then the Fenchel bidual
agrees with the original value at `x`. -/
#check (@_root_.fenchelBidual_eq_of_subdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x : E},
    (∂ f(x)).Nonempty → (f⋆⋆) x = withTopToEReal (f x))
