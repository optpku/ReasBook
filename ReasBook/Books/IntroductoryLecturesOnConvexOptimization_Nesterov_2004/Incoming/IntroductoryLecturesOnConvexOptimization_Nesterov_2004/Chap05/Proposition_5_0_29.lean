/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_27
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_0_15

import ReasLib.Analysis.Convex.Conjugate.Primal
import ReasLib.Analysis.Convex.Subdifferential.WithTopGradient
import ReasLib.Analysis.Convex.SelfConcordance.Conjugate

open scoped ConvexAnalysis Gradient WithTopConvexAnalysis

noncomputable section

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_0_29.lean
Proposition 5.0.29 gives gradient and inverse-Hessian formulas for the real part of the
Fenchel conjugate of a closed convex primal function self-concordant on its nonempty interior.
The chosen Fenchel-support maximizer is interior at every finite dual slope and is unique
among all primal-domain maximizers. At such a slope `s`, the within-domain gradient is
`xStar s` and the ambient dual Hessian is the inverse of the primal Hessian there.
The equality `s = ∇ (withTopRealPart f) x` at an interior point identifies that primal point.
The statements use a finite-dimensional real inner-product space. -/
#check (_root_.ConvexAnalysis.fenchelConjugate_hasGradientWithinAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : ConvexAnalysis.IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ finite_domain (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ finite_domain (f⋆)),
    HasGradientWithinAt (extendedRealRealPart (f⋆)) (xStar s) (finite_domain (f⋆)) s)

#check (_root_.ConvexAnalysis.fenchelConjugate_hessian_eq_inverse :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → WithTop ℝ) (xStar : E → E)
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : ConvexAnalysis.IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ finite_domain (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ finite_domain (f⋆)),
    hessian (extendedRealRealPart (f⋆)) s =
      (hessian (withTopRealPart f) (xStar s)).inverse)

#check (_root_.ConvexAnalysis.fenchelConjugate_hessian_eq_inverse_of_eq_gradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → WithTop ℝ) (xStar : E → E)
    {s x : E}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : ConvexAnalysis.IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s y : E⦄, s ∈ finite_domain (f⋆) → y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = xStar s)
    (hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hs_eq_gradient : s = ∇ (withTopRealPart f) x),
    hessian (extendedRealRealPart (f⋆)) s =
      (hessian (withTopRealPart f) x).inverse)

#check (_root_.ConvexAnalysis.fenchelConjugate_primalHessian_isInvertible_of_fenchelSupport_isMaxOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → WithTop ℝ)
    {s x : E}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : ConvexAnalysis.IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (_hinterior_nonempty : (interior (dom f)).Nonempty)
    (_hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hx_isMaximizer :
      IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x)
    (hx_unique :
      ∀ ⦃y : E⦄, y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = x),
    (hessian (withTopRealPart f) x).IsInvertible)

#check (_root_.ConvexAnalysis.fenchelConjugate_hasGradientAt_of_fenchelSupport_isMaxOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → WithTop ℝ}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : ConvexAnalysis.IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    {s x : E}
    (hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x)
    (hunique :
      ∀ ⦃y : E⦄, y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = x),
    HasGradientAt (extendedRealRealPart (f⋆)) x s)

#check (_root_.ConvexAnalysis.fenchelConjugate_hasGradientWithinAt_of_fenchelSupport_isMaxOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → WithTop ℝ}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : ConvexAnalysis.IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    {s x : E}
    (hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x)
    (hunique :
      ∀ ⦃y : E⦄, y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = x),
    HasGradientWithinAt (extendedRealRealPart (f⋆)) x (finite_domain (f⋆)) s)

#check (_root_.ConvexAnalysis.fenchelConjugate_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : ConvexAnalysis.IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ finite_domain (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ finite_domain (f⋆)),
    HasGradientAt (extendedRealRealPart (f⋆)) (xStar s) s)

#check (_root_.fenchelDual_eq_support_value_of_isMaxOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ}
    {s x : E}
    (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x),
    (f⋆) s = ((inner ℝ s x - withTopRealPart f x : ℝ) : EReal))

#check (_root_.mem_finite_domain_fenchelDual_of_isMaxOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ}
    {s x : E}
    (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x),
    s ∈ finite_domain (f⋆))

#check (_root_.extendedRealRealPart_fenchelDual_eq_support_value_of_isMaxOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ}
    {s x : E}
    (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x),
    extendedRealRealPart (f⋆) s = inner ℝ s x - withTopRealPart f x)

#check (_root_.gradient_eq_of_fenchelSupport_isMaxOn_interior :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → WithTop ℝ}
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    {s x : E}
    (hx : x ∈ interior (dom f))
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x),
    ∇ (withTopRealPart f) x = s)

#check (_root_.fenchelSupport_isMaxOn_of_gradient_eq_interior :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → WithTop ℝ}
    (hf_closedConvex : ClosedConvexFunction f)
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    {t y : E}
    (hy : y ∈ interior (dom f))
    (hgrad : ∇ (withTopRealPart f) y = t),
    IsMaxOn (fun z : E ↦ inner ℝ t z - withTopRealPart f z) (dom f) y)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable {f : E → WithTop ℝ}

/-- A support maximizer in the primal effective domain makes the dual value finite. -/
lemma mem_dom_fenchelDual_of_isMaxOn
    {s x : E}
    (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x) :
    s ∈ dom (f⋆) := by
  exact mem_extendedRealEffectiveDomain_iff.mpr
    (mem_finite_domain_iff.mp (mem_finite_domain_fenchelDual_of_isMaxOn hx hmax))

end

variable [FiniteDimensional ℝ E]

section

variable {f : E → WithTop ℝ} {xStar : E → E}

/-- At every finite dual slope, the unique interior Fenchel-support maximizer gives
the ambient gradient of the conjugate real part under the closed convexity and
self-concordance assumptions. -/
theorem fenchelConjugate_hasGradientAt
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ dom (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ dom (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ dom (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ dom (f⋆)) :
    HasGradientAt (extendedRealRealPart (f⋆)) (xStar s) s := by
  obtain ⟨M, hM⟩ := hself
  have hdom {t : E} (ht : t ∈ finite_domain (f⋆)) : t ∈ dom (f⋆) :=
    mem_extendedRealEffectiveDomain_iff.mpr (mem_finite_domain_iff.mp ht)
  exact ConvexAnalysis.fenchelConjugate_hasGradientAt (f := f) (xStar := xStar)
    hf_closedConvex ⟨M, IsSelfConcordantOnWith.iff_canonical.mp hM⟩ hinterior_nonempty
    (fun {_} ht ↦ hxStar_mem (hdom ht))
    (fun {_} ht ↦ hxStar_isMaximizer (hdom ht))
    (fun {_ _} ht hy hmax ↦ hxStar_unique (hdom ht) hy hmax)
    (mem_finite_domain_iff.mpr (mem_extendedRealEffectiveDomain_iff.mp hs))

end

section

variable (f : E → WithTop ℝ) (xStar : E → E)

omit [FiniteDimensional ℝ E] in
/-- The uniqueness of the Fenchel-support maximizer in the
primal domain identifies it with the chosen branch at a finite dual slope. -/
private lemma maximizer_eq_xStar
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ dom (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s x : E} (hs : s ∈ dom (f⋆)) (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x) :
    x = xStar s := by
  -- This is exactly the owner-level uniqueness hypothesis specialized to the current slope.
  exact hxStar_unique hs hx hmax

/-- The primal Hessian at a unique interior Fenchel-support maximizer of a closed
convex self-concordant primal function is invertible. -/
theorem fenchelConjugate_primalHessian_isInvertible_of_fenchelSupport_isMaxOn {s x : E}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hs : s ∈ dom (f⋆))
    (hx : x ∈ interior (dom f))
    (hx_isMaximizer :
      IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x)
    (hx_unique :
      ∀ ⦃y : E⦄, y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = x) :
    (hessian (withTopRealPart f) x).IsInvertible := by
  obtain ⟨M, hM⟩ := hself
  exact ConvexAnalysis.fenchelConjugate_primalHessian_isInvertible_of_fenchelSupport_isMaxOn
    f hf_closedConvex ⟨M, IsSelfConcordantOnWith.iff_canonical.mp hM⟩ hinterior_nonempty
    (mem_finite_domain_iff.mpr (mem_extendedRealEffectiveDomain_iff.mp hs))
    hx hx_isMaximizer hx_unique

/-- At every finite dual slope, the Hessian of the conjugate real part is the inverse
primal Hessian at the chosen unique interior Fenchel-support maximizer under the closed
convexity and self-concordance assumptions. -/
theorem fenchelConjugate_hessian_eq_inverse
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ dom (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ dom (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ dom (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ dom (f⋆)) :
    hessian (extendedRealRealPart (f⋆)) s =
      (hessian (withTopRealPart f) (xStar s)).inverse := by
  obtain ⟨M, hM⟩ := hself
  have hdom {t : E} (ht : t ∈ finite_domain (f⋆)) : t ∈ dom (f⋆) :=
    mem_extendedRealEffectiveDomain_iff.mpr (mem_finite_domain_iff.mp ht)
  exact ConvexAnalysis.fenchelConjugate_hessian_eq_inverse (f := f) (xStar := xStar)
    hf_closedConvex ⟨M, IsSelfConcordantOnWith.iff_canonical.mp hM⟩ hinterior_nonempty
    (fun {_} ht ↦ hxStar_mem (hdom ht))
    (fun {_} ht ↦ hxStar_isMaximizer (hdom ht))
    (fun {_ _} ht hy hmax ↦ hxStar_unique (hdom ht) hy hmax)
    (mem_finite_domain_iff.mpr (mem_extendedRealEffectiveDomain_iff.mp hs))

end

end
