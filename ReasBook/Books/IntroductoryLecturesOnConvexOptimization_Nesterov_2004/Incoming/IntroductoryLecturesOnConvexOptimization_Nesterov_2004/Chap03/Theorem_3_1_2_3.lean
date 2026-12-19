/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import ReasLib.Analysis.Convex.PartialInfimum

universe u v

open scoped ConvexAnalysis

/- The constrained partial infimum takes the infimum of the objective over the feasible
fiber above each first coordinate. Its `EReal` values record `⊤` for an empty fiber and
`⊥` for a real fiber unbounded below. On its finite-value domain, its real part agrees
with the real infimum of the fiber values when the objective is real-valued. -/

#check (_root_.partialInfProjection : ∀ {X : Type u} {Y : Type v},
    Set (X × Y) → (X × Y → EReal) → X → EReal)

#check (_root_.partialInfProjection_eq_sInf : ∀ {X : Type u} {Y : Type v}
    {Q : Set (X × Y)} {φ : X × Y → EReal} {x : X},
    partialInfProjection Q φ x =
      sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}))

#check (_root_.partialInfProjection_eq_fiberInfimum : ∀ {X : Type u} {Y : Type v}
    (Q : Set (X × Y)) (φ : X × Y → EReal) (x : X),
    partialInfProjection Q φ x =
      fiberInfimum (fun z : Q ↦ z.val.1) (fun z : Q ↦ φ z.val) x)

#check (_root_.fiber_value_set_nonempty_bddBelow_of_mem_dom : ∀ {X : Type u} {Y : Type v}
    {Q : Set (X × Y)} {φ : X × Y → ℝ} {x : X}
    (hx : x ∈ dom (partialInfProjection Q (Real.toEReal ∘ φ))),
    (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}).Nonempty ∧
      BddBelow (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}))

#check (_root_.extendedRealRealPart_partialInfProjection_eq_sInf : ∀ {X : Type u} {Y : Type v}
    {Q : Set (X × Y)} {φ : X × Y → ℝ} {x : X}
    (hx : x ∈ dom (partialInfProjection Q (Real.toEReal ∘ φ))),
    extendedRealRealPart (partialInfProjection Q (Real.toEReal ∘ φ)) x =
      sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}))

#check (_root_.exists_fiber_value_lt_sInf_add : ∀ {X : Type u} {Y : Type v}
    {Q : Set (X × Y)} {φ : X × Y → ℝ} {x : X} {ε : ℝ}
    (hx : x ∈ dom (partialInfProjection Q (Real.toEReal ∘ φ))) (hε : 0 < ε),
    ∃ z : X × Y, z ∈ Q ∧ z.1 = x ∧
      φ z < sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}) + ε)

#check (_root_.exists_feasible_of_mem_dom_partialInfProjection : ∀ {X : Type u} {Y : Type v}
    {Q : Set (X × Y)} {φ : X × Y → EReal} {x : X}
    (hx : x ∈ dom (partialInfProjection Q φ)),
    ∃ y : Y, (x, y) ∈ Q)

#check (_root_.partialInfProjection_eq_toEReal_extendedRealRealPart : ∀ {X : Type u} {Y : Type v}
    {Q : Set (X × Y)} {φ : X × Y → EReal}
    (hQdom : Q ⊆ dom φ),
    partialInfProjection Q φ =
      partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ))

#check (_root_.convex_dom_partialInfProjection : ∀ {X : Type u} {Y : Type v}
    [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    {Q : Set (X × Y)} {φ : X × Y → EReal}
    (hQ : Convex ℝ Q)
    (hfinite :
      ∀ ⦃x : X⦄, (∃ y : Y, (x, y) ∈ Q) →
        x ∈ dom (partialInfProjection Q φ)),
    Convex ℝ (dom (partialInfProjection Q φ)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_2_3.lean
For a convex feasible set `Q` and an objective whose real part is convex on `dom φ`,
the constrained partial infimum has a convex real part on its finite-value domain.
The hypothesis `Q ⊆ dom φ` excludes both infinities pointwise on `Q`. Finiteness of the
infimum on every feasible fiber is a separate assumption. In particular, it rules out
`-∞` on the first-coordinate projection of `Q`. -/
#check (_root_.partialInfProjection_convexOn : ∀ {X : Type u} {Y : Type v}
    [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    {Q : Set (X × Y)} {φ : X × Y → EReal}
    (hQ : Convex ℝ Q)
    (hφ : ConvexOn ℝ (dom φ) (extendedRealRealPart φ))
    (hQdom : Q ⊆ dom φ)
    (hfinite :
      ∀ ⦃x : X⦄, (∃ y : Y, (x, y) ∈ Q) →
        x ∈ dom (partialInfProjection Q φ)),
    ConvexOn ℝ (dom (partialInfProjection Q φ))
      (extendedRealRealPart (partialInfProjection Q φ)))
