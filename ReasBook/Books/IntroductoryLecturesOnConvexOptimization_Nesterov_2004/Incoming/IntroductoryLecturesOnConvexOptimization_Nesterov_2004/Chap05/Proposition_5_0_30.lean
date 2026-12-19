/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_27
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_0_29

import ReasLib.Analysis.Convex.Conjugate.Hessian
import ReasLib.Analysis.Convex.SelfConcordance.Conjugate

open Filter
open scoped ConvexAnalysis Gradient WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_0_30.lean
Proposition 5.0.30 differentiates the inverse-Hessian identity (5.u341) along the chosen
Fenchel-support maximizer branch. The chapter's dual domain `dom (f⋆)` equals
`finite_domain (f⋆)` by `mem_extendedRealEffectiveDomain_iff` and `mem_finite_domain_iff`,
since both exclude both infinite values. Genuine invertibility records the hypothesis behind
the totalized operator inverse. The within derivative uses the unique tangent and convergence
of the branch within the stated domains. -/
#check (_root_.ConvexAnalysis.fenchel_hessian_fderivWithin :
  ∀
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 3 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_gradient_eq :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        ∇ (withTopRealPart f) (xStar s) = s)
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    (hdual_hessian_eq_inverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        hessian (extendedRealRealPart (f⋆)) s =
          (hessian (withTopRealPart f) (xStar s)).inverse)
    {s : E} (hs : s ∈ finite_domain (f⋆))
    (hunique : UniqueDiffWithinAt ℝ (finite_domain (f⋆)) s)
    (hxStar_tendsto :
      Filter.Tendsto xStar (nhdsWithin s (finite_domain (f⋆)))
        (nhdsWithin (xStar s) (interior (dom f))))
    (h : E),
    fderivWithin ℝ (hessian (extendedRealRealPart (f⋆))) (finite_domain (f⋆)) s h =
      -((hessian (extendedRealRealPart (f⋆)) s).comp
        ((fderiv ℝ (hessian (withTopRealPart f)) (xStar s)
            ((hessian (extendedRealRealPart (f⋆)) s) h)).comp
          (hessian (extendedRealRealPart (f⋆)) s))))

/- If the branch derivative is already given, use the within formula directly.
The open-domain formula uses the ambient branch derivative and ordinary `fderiv`. -/
#check (_root_.ConvexAnalysis.fenchel_hessian_fderivWithin_of_branch :
  ∀
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 3 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    (hdual_hessian_eq_inverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        hessian (extendedRealRealPart (f⋆)) s =
          (hessian (withTopRealPart f) (xStar s)).inverse)
    {s : E} (hs : s ∈ finite_domain (f⋆))
    (hunique : UniqueDiffWithinAt ℝ (finite_domain (f⋆)) s)
    (hxStar_hasFDerivWithinAt :
      HasFDerivWithinAt xStar (hessian (extendedRealRealPart (f⋆)) s) (finite_domain (f⋆)) s)
    (h : E),
    fderivWithin ℝ (hessian (extendedRealRealPart (f⋆))) (finite_domain (f⋆)) s h =
      -((hessian (extendedRealRealPart (f⋆)) s).comp
        ((fderiv ℝ (hessian (withTopRealPart f)) (xStar s)
            ((hessian (extendedRealRealPart (f⋆)) s) h)).comp
          (hessian (extendedRealRealPart (f⋆)) s))))

#check (_root_.ConvexAnalysis.fenchel_hessian_fderiv_of_isOpen :
  ∀
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 3 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    (hdual_hessian_eq_inverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        hessian (extendedRealRealPart (f⋆)) s =
          (hessian (withTopRealPart f) (xStar s)).inverse)
    (hdom_open : IsOpen (finite_domain (f⋆)))
    {s : E} (hs : s ∈ finite_domain (f⋆))
    (hxStar_hasFDerivAt :
      HasFDerivAt xStar (hessian (extendedRealRealPart (f⋆)) s) s)
    (h : E),
    fderiv ℝ (hessian (extendedRealRealPart (f⋆))) s h =
      -((hessian (extendedRealRealPart (f⋆)) s).comp
        ((fderiv ℝ (hessian (withTopRealPart f)) (xStar s)
            ((hessian (extendedRealRealPart (f⋆)) s) h)).comp
          (hessian (extendedRealRealPart (f⋆)) s))))

#check (_root_.ConvexAnalysis.fenchelBranch_hasFDerivAt :
  ∀
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_continuousAt :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → ContinuousAt xStar s)
    (hxStar_local_rightInverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → ∀ᶠ t in nhds s, ∇ (withTopRealPart f) (xStar t) = t)
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    {s : E} (hs : s ∈ finite_domain (f⋆)),
    HasFDerivAt xStar ((hessian (withTopRealPart f) (xStar s)).inverse) s)

#check (_root_.ConvexAnalysis.fenchelConjugate_hasGradientAt :
  ∀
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

#check (_root_.ConvexAnalysis.fenchelConjugate_gradient_eq :
  ∀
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
    ∇ (extendedRealRealPart (f⋆)) s = xStar s)

/- Interior Fenchel-support maximality gives stationarity at the chosen branch point.
Its primal domain membership follows from interior inclusion. The gradient of a pointwise
`C³` primal real part is `C²`, and pointwise `C²` regularity gives differentiability of the
primal gradient, whose derivative is the operator Hessian. -/
#check (_root_.gradient_eq_of_fenchelSupport_isMaxOn_interior :
  ∀ {f : E → WithTop ℝ}, ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)) →
    ∀ {s x : E}, x ∈ interior (dom f) →
      IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x →
        ∇ (withTopRealPart f) x = s)

#check (@_root_.interior_subset :
  ∀ {X : Type u} [TopologicalSpace X] {S : Set X}, interior S ⊆ S)

#check (_root_.ContDiffAt.gradient_succ :
  ∀ {n : ℕ∞} {f : E → ℝ} {x : E}, ContDiffAt ℝ (n + 1) f x →
    ContDiffAt ℝ n (gradient f) x)

#check (_root_.ContDiffAt.differentiableAt_gradient_of_two :
  ∀ {f : E → ℝ} {x : E}, ContDiffAt ℝ 2 f x → DifferentiableAt ℝ (gradient f) x)

#check (_root_.ContDiffAt.hasFDerivAt_hessian_inverse :
  ∀ {f : E → ℝ} {x : E}, ContDiffAt ℝ 3 f x → (hessian f x).IsInvertible →
    ∃ D : E →L[ℝ] (E →L[ℝ] E),
      HasFDerivAt (fun y ↦ (hessian f y).inverse) D x ∧
      ∀ h, D h = -((hessian f x).inverse.comp
        ((fderiv ℝ (hessian f) x h).comp (hessian f x).inverse)))
