/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_24
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.DikinMembership

-- Declarations for this item will be appended below by the statement pipeline.

open scoped NewtonDecrement SelfConcordantAuxiliaryFunction
open SelfConcordantNewtonVariant

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Damped steps give a uniform decrease when the decrement exceeds the threshold.
The effective-domain theorem uses a near-minimizer and one feasible step.
The whole-space versions below are specializations. -/

namespace IsSelfConcordantOnWith

section

variable {Mf : NNReal} {f : E → ℝ}
variable [IsSelfConcordantOnWith Set.univ Mf f] [HasPositiveDefiniteHessianOn Set.univ f]

/-- Helper for Theorem 5.1.16: this is the damped Newton orbit on the whole space started from
the origin. -/
def damped_newton_iterate_from_zero
    (f : E → ℝ) (Mg : NNReal) [IsSelfConcordantOnWith Set.univ Mg f]
    [HasPositiveDefiniteHessianOn Set.univ f] : ℕ → E
  | 0 => 0
  | n + 1 =>
      selfConcordantNewtonNextPoint f Mg .damped
        (damped_newton_iterate_from_zero f Mg n)
        (Set.mem_univ _)
        (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem
          (dom := Set.univ) (f := f) (Set.mem_univ _))

/-- Helper for Theorem 5.1.16: on `Set.univ`, the determinant-based and positive-definite-domain
Newton decrement owners agree. -/
lemma newtonDecrement_det_eq_posDef_univ
    {Mg : NNReal} [IsSelfConcordantOnWith Set.univ Mg f] (x : E) :
    NewtonDecrement.ofDetNeZero Mg f (Set.mem_univ x)
      (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem
        (dom := Set.univ) (f := f) (Set.mem_univ x)) =
      λ[f; x | Set.mem_univ x] := by
  -- Both Chapter 5 owners expand to the same inverse-Hessian pairing formula.
  calc
    NewtonDecrement.ofDetNeZero Mg f (Set.mem_univ x)
        (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem
          (dom := Set.univ) (f := f) (Set.mem_univ x)) =
      Real.sqrt (inner ℝ (gradient f x) ((hessian f x).inverse (gradient f x))) := by
        simpa using
          (NewtonDecrement.ofDetNeZero_def Mg f
            (dom := Set.univ) (x := x) (hx := Set.mem_univ x)
            (hH := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem
              (dom := Set.univ) (f := f) (Set.mem_univ x)))
    _ = λ[f; x | Set.mem_univ x] := by
      symm
      simpa using
        (NewtonDecrement.ofPosDefMem_def f x (dom := Set.univ) (hx := Set.mem_univ x))

/-- Helper for Theorem 5.1.16: once the canonical `ω` argument is at least `1`, the textbook
lower bound from Lemma 5.1.5 yields the uniform estimate `ω ≥ 3 / 10`. -/
lemma selfConcordantOmega_ge_three_tenths_of_one_le
    {tω : Set.Ioi (-1 : ℝ)} (htω : 1 ≤ (tω : ℝ)) :
    (3 / 10 : ℝ) ≤ ω tω := by
  -- Specializing Lemma 5.1.5 at the scalar value `t = tω` exposes the rational lower bound.
  have hbounds :=
    selfConcordantOmega_bounds (t := (tω : ℝ)) (by linarith [htω])
  rcases hbounds with ⟨hlower, -⟩
  have hdenom_pos : 0 < 2 * (1 + (2 / 3 : ℝ) * (tω : ℝ)) := by positivity
  have hratio :
      (3 / 10 : ℝ) ≤
        (tω : ℝ) ^ 2 / (2 * (1 + (2 / 3 : ℝ) * (tω : ℝ))) := by
    refine (le_div_iff₀ hdenom_pos).2 ?_
    nlinarith [htω]
  exact hratio.trans (by simpa using hlower)

omit [HasPositiveDefiniteHessianOn Set.univ f] in
/-- A point within (3/(10M^2)) of the infimum must have small Newton decrement.
One damped step would otherwise go strictly below the infimum. -/
lemma exists_point_newtonDecrement_lt_inv_on_domain
    {D : Set E} {M : NNReal} (hs : IsSelfConcordantOnWith D M f)
    [HasPositiveDefiniteHessianOn D f]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension D f))]
    (hM : 0 < (M : ℝ)) (hD : D.Nonempty) (hbelow : BddBelow (f '' D)) :
    ∃ x : D, λ[f; (x : E) | x.2] < 1 / (M : ℝ) := by
  let c : ℝ := (1 / (M : ℝ) ^ (2 : ℕ)) * (3 / 10 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨_,⟨x,hx,rfl⟩,hsmall⟩ := exists_lt_of_csInf_lt (hD.image f)
    (lt_add_of_pos_right (sInf (f '' D)) hc)
  refine ⟨⟨x,hx⟩,?_⟩
  change λ[f; x | hx] < 1 / (M : ℝ)
  by_contra! hlarge
  have hd := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := f) hx
  have hM0 : M ≠ 0 := by exact_mod_cast hM.ne'
  let t := NewtonDecrement.omegaArgOfDetNeZero M f hx hd
  have ht : 1 ≤ (t : ℝ) := by
    rw [show (t : ℝ) = (M : ℝ) * NewtonDecrement.ofDetNeZero M f hx hd from
      NewtonDecrement.coe_omegaArgOfDetNeZero M f hx hd]
    rw [mul_comm]
    exact (div_le_iff₀ hM).mp hlarge
  have hb : c ≤ (1 / (M : ℝ) ^ (2 : ℕ)) * ω t :=
    mul_le_mul_of_nonneg_left (selfConcordantOmega_ge_three_tenths_of_one_le ht) (by positivity)
  have hy := hs.mem_domain_of_mem_reciprocal_dikin Fact.out hx
    (damped_step_mem_openDikinEllipsoid (Mf := M) (f := f) hx hd hM0)
  have hlo := csInf_le hbelow (Set.mem_image_of_mem f hy)
  have hstep := selfConcordant_dampedNewtonStep_value_decrease (Mf := M) (f := f) hx hd hM0
  exact (not_lt_of_ge hlo) ((hstep.trans (sub_le_sub le_rfl hb)).trans_lt
    (sub_lt_iff_lt_add.mpr hsmall))

omit [HasPositiveDefiniteHessianOn Set.univ f] in
/-- Theorem 5.1.16 on a nonempty effective domain. If the parameter vanishes we can
increase it before choosing a near-minimizer. -/
theorem existsUnique_isMinOn_domain_of_bddBelow
    {D : Set E} {M : NNReal} (hs : IsSelfConcordantOnWith D M f)
    [HasPositiveDefiniteHessianOn D f]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension D f))]
    (hD : D.Nonempty) (hbelow : BddBelow (f '' D)) :
    ∃! z : D, IsMinOn f D (z : E) := by
  letI hs' : IsSelfConcordantOnWith D (M + 1) f := hs.of_le (by simp)
  obtain ⟨x,hx⟩ := exists_point_newtonDecrement_lt_inv_on_domain hs' (by positivity) hD hbelow
  obtain ⟨z,hz⟩ := exists_isMinOn_of_newtonDecrement_lt_inv x.2 hx
  exact ⟨z,hz,fun y hy => eq_of_isMinOn_of_isMinOn hs y z hy hz⟩

omit [HasPositiveDefiniteHessianOn Set.univ f] in
private lemma closed_univ_extension {M : NNReal} (hs : IsSelfConcordantOnWith Set.univ M f) :
    ClosedConvexFunction (fenchelPrimalExtension Set.univ f) := by
  have h := closedConvexFunction_coe_of_convexOn_continuous hs.convexOn
    (continuousOn_univ.mp hs.contDiffOn.continuousOn)
  rw [show fenchelPrimalExtension Set.univ f = fun x => (f x : WithTop ℝ) by
    funext x
    exact fenchelPrimalExtension_apply_of_mem (Set.mem_univ x)]
  exact h

/-- Whole-space specialization of the preceding small-decrement bound. -/
lemma exists_point_newtonDecrement_lt_inv_of_bddBelow
    {Mg : NNReal} [hs : IsSelfConcordantOnWith Set.univ Mg f]
    (hMg : 0 < (Mg : ℝ)) (hbelow : BddBelow (Set.range f)) :
    ∃ x : E, λ[f; x | Set.mem_univ x] < 1 / (Mg : ℝ) := by
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension Set.univ f)) :=
    ⟨closed_univ_extension hs⟩
  obtain ⟨x,hx⟩ := exists_point_newtonDecrement_lt_inv_on_domain hs hMg
    Set.univ_nonempty (by simpa using hbelow)
  exact ⟨x,hx⟩

/-- Helper for Theorem 5.1.16: a point with Newton decrement below `1 / M_g` yields the unique
whole-space minimizer by Theorem 5.1.13. -/
lemma existsUnique_isMinOn_univ_of_newtonDecrement_lt_inv
    {Mg : NNReal} [IsSelfConcordantOnWith Set.univ Mg f]
    {x : E} (hx : λ[f; x | Set.mem_univ x] < 1 / (Mg : ℝ)) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension Set.univ f)) :=
    ⟨closed_univ_extension (M := Mg) inferInstance⟩
  rcases existsUnique_isMinOn_with_suboptimality_bound_of_newtonDecrement_lt_inv
      (Mf := Mg) (f := f) (dom := Set.univ) (x := x) (Set.mem_univ x) hx with
    ⟨xStar, hxStar, huniq⟩
  refine ⟨xStar.1, hxStar.1, ?_⟩
  intro y hy
  have hy_value : f y = f xStar := by
    have hy_le : f y ≤ f xStar := (isMinOn_univ_iff.mp hy) xStar
    have hxStar_le : f xStar ≤ f y := (isMinOn_univ_iff.mp hxStar.1) y
    exact le_antisymm hy_le hxStar_le
  have hy_bound :
      f x - f y ≤
        (1 / (Mg : ℝ) ^ (2 : ℕ)) *
          ω_* (NewtonDecrement.omegaStarArgOfPosDefMem Mg f x (Set.mem_univ x) hx) := by
    simpa [hy_value] using hxStar.2
  have hy_sub :
      ((⟨y, Set.mem_univ y⟩ : Set.univ) : E) = y := rfl
  have hy_eq_sub : (⟨y, Set.mem_univ y⟩ : Set.univ) = xStar := by
    apply huniq
    simpa [hy_sub] using And.intro hy hy_bound
  exact congrArg Subtype.val hy_eq_sub

-- Proof sketch: boundedness below is expressed by `BddBelow (Set.range f)`, the canonical
-- whole-space image owner. Positive-definite Hessian on `Set.univ` supplies the strict convexity
-- needed for uniqueness once existence is obtained.
/-- Theorem 5.1.16: on a finite-dimensional real inner-product space, if a self-concordant
objective on the whole space has positive-definite Hessian everywhere and is bounded below, then
it attains a unique global minimum. -/
theorem existsUnique_isMinOn_of_bddBelow
    {M0 : NNReal} [IsSelfConcordantOnWith Set.univ M0 f]
    (hbelow : BddBelow (Set.range f)) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  -- Route correction: make the implicit self-concordance parameter explicit in the local header
  -- so the enlarged parameter `Mg = M0 + 1` is available inside the theorem body.
  let Mg : NNReal := M0 + 1
  have hMg_le : M0 ≤ Mg := by
    dsimp [Mg]
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (1 : NNReal))
  have hMg_pos : 0 < (Mg : ℝ) := by
    dsimp [Mg]
    positivity
  have hself_Mg : IsSelfConcordantOnWith Set.univ Mg f :=
    IsSelfConcordantOnWith.of_le
      (dom := Set.univ) (f := f) (h := inferInstance) hMg_le
  letI : IsSelfConcordantOnWith Set.univ Mg f := hself_Mg
  -- First find a point with small Newton decrement for the enlarged self-concordance constant.
  rcases exists_point_newtonDecrement_lt_inv_of_bddBelow
      (f := f) (Mg := Mg) hMg_pos hbelow with ⟨x, hx⟩
  -- Then Theorem 5.1.13 upgrades that point to the unique whole-space minimizer.
  exact existsUnique_isMinOn_univ_of_newtonDecrement_lt_inv (f := f) (Mg := Mg) hx

end

end IsSelfConcordantOnWith

end
