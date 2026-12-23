/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Conjugate.Primal
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5_2

universe u

open scoped ConvexAnalysis WithTopConvexAnalysis

section

variable {n : ℕ}

/- Definition 5.0.27 identifies the Fenchel conjugate on `ℝⁿ`, written `f⋆`. -/
#check (_root_.fenchelDual :
  (EuclideanSpace ℝ (Fin n) → WithTop ℝ) → EuclideanSpace ℝ (Fin n) → EReal)

variable (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)

/- Definition 5.0.27 also identifies the dual effective domain as the set where `f⋆` is finite. -/
#check (_root_.finite_domain (f⋆) : Set (EuclideanSpace ℝ (Fin n)))

/- Restricting the Fenchel-dual supremum to the primal effective domain gives the textbook formula. -/
#check (_root_.fenchelDual_apply_eq_sSup_image_dom :
  ∀ (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (s : EuclideanSpace ℝ (Fin n)),
    (f⋆) s =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
        (inner ℝ s x : EReal) - withTopToEReal (f x)) '' dom f))

end

/- On a nonempty primal effective domain, the dual value is finite exactly when the real
Fenchel support image is bounded above. -/
#check (@_root_.mem_finite_domain_fenchelDual_iff_bddAbove :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → WithTop ℝ}, (dom f).Nonempty → ∀ {s : F},
    s ∈ finite_domain (f⋆) ↔
      BddAbove ((fun x : F ↦ inner ℝ s x - withTopRealPart f x) '' dom f))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_27.lean
Definition 5.0.27 characterizes the finite dual domain by boundedness below of the real affine gap
on the nonempty primal effective domain.
-/
#check (@_root_.mem_finite_domain_fenchelDual_iff_bddBelow :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → WithTop ℝ}, (dom f).Nonempty → ∀ {s : F},
    s ∈ finite_domain (f⋆) ↔
      BddBelow ((fun x : F ↦ withTopRealPart f x - inner ℝ s x) '' dom f))

/-- For a nonempty primal effective domain, membership in the textbook dual effective domain
is equivalent to boundedness below of the real affine gap on the primal domain. -/
theorem mem_dom_fenchelDual_iff {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → WithTop ℝ} (hdom : (dom f).Nonempty) {s : F} :
    s ∈ dom (f⋆) ↔
      BddBelow ((fun x : F ↦ withTopRealPart f x - inner ℝ s x) '' dom f) := by
  rw [mem_extendedRealEffectiveDomain_iff, ← mem_finite_domain_iff (f := f⋆) (x := s)]
  exact mem_finite_domain_fenchelDual_iff_bddBelow hdom
