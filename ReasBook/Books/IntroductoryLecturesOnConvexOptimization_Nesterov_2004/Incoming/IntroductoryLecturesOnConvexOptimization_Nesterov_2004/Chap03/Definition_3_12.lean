/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_4_1

import ReasLib.Analysis.InnerProductSpace.OrientedHyperplane

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_12.lean
Definition 3.12 gives three notions of separation for two sets by an oriented hyperplane
specified by a nonzero normal and one real offset. In the textbook the ambient space is
ℝⁿ, recovered by taking `E = EuclideanSpace ℝ (Fin n)`. The first set lies on the lower
side and the second on the upper side. Part (1) uses opposite closed half-spaces.
Part (2) also requires at least one whole side to lie in its open half-space.
Part (3) requires opposite open half-spaces, with pointwise strict bounds at the same offset.
The hyperplane, support, and point-separation clauses are covered in Definition 3.1.4.1.
-/
#check (@_root_.AffineHyperplane.SeparatesSets :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E],
    AffineHyperplane E → Set E → Set E → Prop)
#check (@_root_.AffineHyperplane.StrictlySeparatesSets :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E],
    AffineHyperplane E → Set E → Set E → Prop)
#check (@_root_.AffineHyperplane.StronglySeparatesSets :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E],
    AffineHyperplane E → Set E → Set E → Prop)

#check (@_root_.AreSeparable :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → Set E → Prop)
#check (@_root_.AreStrictlySeparable :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → Set E → Prop)
#check (@_root_.AreStronglySeparable :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → Set E → Prop)

#check (@_root_.areStronglySeparable_empty_singleton :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] (x : E),
    AreStronglySeparable (∅ : Set E) ({x} : Set E))
#check (@_root_.areSeparable_iff :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {Q₁ Q₂ : Set E},
    AreSeparable Q₁ Q₂ ↔
      ∃ g : E, ∃ _ : g ≠ 0, ∃ γ : ℝ,
        (∀ x ∈ Q₁, inner ℝ g x ≤ γ) ∧
          ∀ y ∈ Q₂, γ ≤ inner ℝ g y)
#check (@_root_.areStrictlySeparable_iff :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {Q₁ Q₂ : Set E},
    AreStrictlySeparable Q₁ Q₂ ↔
      ∃ g : E, ∃ _ : g ≠ 0, ∃ γ : ℝ,
        ((∀ x ∈ Q₁, inner ℝ g x ≤ γ) ∧
          ∀ y ∈ Q₂, γ ≤ inner ℝ g y) ∧
            ((∀ x ∈ Q₁, inner ℝ g x < γ) ∨
              ∀ y ∈ Q₂, γ < inner ℝ g y))
#check (@_root_.areStronglySeparable_iff :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {Q₁ Q₂ : Set E},
    AreStronglySeparable Q₁ Q₂ ↔
      ∃ g : E, ∃ _ : g ≠ 0, ∃ γ : ℝ,
        (∀ x ∈ Q₁, inner ℝ g x < γ) ∧
          ∀ y ∈ Q₂, γ < inner ℝ g y)
#check (@_root_.AreStronglySeparable.exists_separatesPointFromWith :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E} {x : E},
    AreStronglySeparable Q ({x} : Set E) →
      ∃ g : E, ∃ γ : ℝ, SeparatesPointFromWith Q x g γ ∧ γ < inner ℝ g x)
