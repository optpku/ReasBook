/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_2

/-! # The standard logarithmic barrier on the positive orthant, (5.4.3) -/
noncomputable section
open EuclideanSpace (positiveOrthant)
open scoped HessianLocalNorm

variable {n : ℕ}
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Xₙ" => positiveOrthant n

/-- Helper for Theorem 5.4.7.13: a single coordinate-positive half-space `{x | 0 < x i}` is
open. -/
private theorem coordinatePositiveSet_isOpen (i : Fin n) :
    IsOpen {x : Eₙ | 0 < x i} := by
  exact isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- Helper for Theorem 5.4.7.13: a single coordinate-positive half-space `{x | 0 < x i}` is
convex. -/
private theorem coordinatePositiveSet_convex (i : Fin n) :
    Convex ℝ {x : Eₙ | 0 < x i} := by
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x i := hx
  have hy' : 0 < y i := hy
  have hcomb : 0 < a * x i + b * y i := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by nlinarith
      nlinarith [hy', hb1]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb (le_of_lt hy'))
  simpa [Pi.smul_apply, Pi.add_apply] using hcomb

/-- Helper for Theorem 5.4.7.13: the coordinate logarithmic barrier `x ↦ -log (x i)` is `C³` on
`{x | 0 < x i}`. -/
private theorem coordinateNegLog_contDiffOn (i : Fin n) :
    ContDiffOn ℝ 3 (fun x : Eₙ ↦ -Real.log (x i)) {x : Eₙ | 0 < x i} := by
  have hcoord :
      ContDiffOn ℝ 3 (fun y : Eₙ ↦ y i) {y : Eₙ | 0 < y i} := by
    simpa using
      (show ContDiffOn ℝ 3 (fun y : Eₙ ↦ y i) {y : Eₙ | 0 < y i} from
        contDiffOn_piLp_apply (2 : ENNReal))
  have hlog : ContDiffOn ℝ 3 (fun z : ℝ ↦ -Real.log z) (Set.Ioi (0 : ℝ)) := by
    intro z hz
    simpa using (Real.contDiffAt_log.2 (ne_of_gt hz)).neg.contDiffWithinAt
  simpa [Function.comp] using! hlog.comp hcoord (fun y hy ↦ hy)

/-- Helper for Theorem 5.4.7.13: differentiating the affine slice of `x ↦ -log (x i)` gives the
expected inverse-affine formula. -/
private theorem coordinateNegLog_directionalSlice_deriv
    (i : Fin n) (x u : Eₙ) (t : ℝ) :
    deriv (directionalSlice (fun y : Eₙ ↦ -Real.log (y i)) x u) t =
      -u i * (u i * t + x i)⁻¹ := by
  change deriv (-fun s : ℝ ↦ Real.log (x i + s * u i)) t = -u i * (u i * t + x i)⁻¹
  calc
    deriv (-fun s : ℝ ↦ Real.log (x i + s * u i)) t
        = -deriv (fun s : ℝ ↦ Real.log (x i + s * u i)) t := by
            simpa using (deriv.neg (f := fun s : ℝ ↦ Real.log (x i + s * u i)) (x := t))
    _ = -deriv (fun s : ℝ ↦ Real.log (u i * s + x i)) t := by
          congr 1
          exact congrArg (fun f : ℝ → ℝ ↦ deriv f t) <| by
            funext s
            ring
    _ = -(u i * deriv (fun s : ℝ ↦ Real.log (s + x i)) (u i * t)) := by
          congr 1
          simpa [Function.comp] using
            deriv_comp_mul_left (u i) (fun s : ℝ ↦ Real.log (s + x i)) t
    _ = -(u i * (u i * t + x i)⁻¹) := by
          rw [deriv_comp_add_const, Real.deriv_log]
    _ = -u i * (u i * t + x i)⁻¹ := by ring

/-- Helper for Theorem 5.4.7.13: the second directional derivative of `x ↦ -log (x i)` is the
reciprocal-square coordinate formula. -/
private theorem coordinateNegLog_secondDirectionalDerivative_eq
    (i : Fin n) {x u : Eₙ} (hx : 0 < x i) :
    secondDirectionalDerivative (fun y : Eₙ ↦ -Real.log (y i)) x u =
      u i ^ (2 : ℕ) / x i ^ (2 : ℕ) := by
  calc
    secondDirectionalDerivative (fun y : Eₙ ↦ -Real.log (y i)) x u
        = deriv (deriv (directionalSlice (fun y : Eₙ ↦ -Real.log (y i)) x u)) 0 := by
            simp [secondDirectionalDerivative, iteratedDeriv_succ]
    _ = deriv (fun t : ℝ ↦ -u i * (u i * t + x i)⁻¹) 0 := by
          congr 1
          funext t
          rw [coordinateNegLog_directionalSlice_deriv]
    _ = (-u i) * deriv (fun t : ℝ ↦ (u i * t + x i)⁻¹) 0 := by
          rw [deriv_const_mul_field]
    _ = (-u i) * (u i * deriv (fun t : ℝ ↦ (t + x i)⁻¹) (u i * 0)) := by
          congr 1
          simpa [Function.comp] using
            deriv_comp_mul_left (u i) (fun t : ℝ ↦ (t + x i)⁻¹) 0
    _ = (-u i) * (u i * deriv Inv.inv (x i)) := by
          rw [deriv_comp_add_const]
          simp
    _ = (-u i) * (u i * (-(x i ^ (2 : ℕ))⁻¹)) := by
          rw [deriv_inv]
    _ = u i ^ (2 : ℕ) / x i ^ (2 : ℕ) := by
          field_simp [hx.ne']

/-- Helper for Theorem 5.4.7.13: the Hessian quadratic form of `x ↦ -log (x i)` matches the
reciprocal-square coordinate formula. -/
private theorem coordinateNegLog_hessianQuadraticForm_eq
    (i : Fin n) {x u : Eₙ} (hx : 0 < x i) :
    inner ℝ u (hessian (fun y : Eₙ ↦ -Real.log (y i)) x u) =
      u i ^ (2 : ℕ) / x i ^ (2 : ℕ) := by
  have hcont : ContDiffAt ℝ 2 (fun y : Eₙ ↦ -Real.log (y i)) x := by
    exact
      ((coordinateNegLog_contDiffOn (n := n) i).of_le (by norm_num)).contDiffAt
        ((coordinatePositiveSet_isOpen (n := n) i).mem_nhds hx)
  calc
    inner ℝ u (hessian (fun y : Eₙ ↦ -Real.log (y i)) x u)
        = secondDirectionalDerivative (fun y : Eₙ ↦ -Real.log (y i)) x u := by
            symm
            exact secondDirectionalDerivative_eq_hessian_quadratic_form hcont
    _ = u i ^ (2 : ℕ) / x i ^ (2 : ℕ) :=
      coordinateNegLog_secondDirectionalDerivative_eq (n := n) i hx

/-- Helper for Theorem 5.4.7.13: the Hessian local norm of `x ↦ -log (x i)` is `|u i| / x i`. -/
private theorem coordinateNegLog_hessianLocalNorm_eq_abs_div
    (i : Fin n) {x u : Eₙ} (hx : 0 < x i) :
    ‖u‖[(fun y : Eₙ ↦ -Real.log (y i)); x] = |u i| / x i := by
  rw [hessianLocalNorm_def, coordinateNegLog_hessianQuadraticForm_eq (n := n) i hx, ← div_pow,
    Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hx]

/-- Helper for Theorem 5.4.7.13: the third directional derivative of `x ↦ -log (x i)` is the
reciprocal-cubic coordinate formula. -/
private theorem coordinateNegLog_thirdDirectionalDerivative_eq
    (i : Fin n) {x u : Eₙ} (hx : 0 < x i) :
    thirdDirectionalDerivative (fun y : Eₙ ↦ -Real.log (y i)) x u =
      -2 * u i ^ (3 : ℕ) / x i ^ (3 : ℕ) := by
  have hinv :
      iteratedDeriv 2 (fun t : ℝ ↦ (u i * t + x i)⁻¹) 0 =
        2 * u i ^ (2 : ℕ) * x i ^ (-3 : ℤ) := by
    rw [iteratedDeriv_eq_iterate]
    simpa [pow_two] using congrArg (fun f : ℝ → ℝ ↦ f 0) (iter_deriv_inv_linear 2 (u i) (x i))
  calc
    thirdDirectionalDerivative (fun y : Eₙ ↦ -Real.log (y i)) x u
        = iteratedDeriv 2 (deriv (directionalSlice (fun y : Eₙ ↦ -Real.log (y i)) x u)) 0 := by
            simp [thirdDirectionalDerivative, iteratedDeriv_succ']
    _ = iteratedDeriv 2 (fun t : ℝ ↦ -u i * (u i * t + x i)⁻¹) 0 := by
          congr 1
          funext t
          rw [coordinateNegLog_directionalSlice_deriv]
    _ = -u i * iteratedDeriv 2 (fun t : ℝ ↦ (u i * t + x i)⁻¹) 0 := by
          simp
    _ = -u i * (2 * u i ^ (2 : ℕ) * x i ^ (-3 : ℤ)) := by
          rw [hinv]
    _ = -2 * u i ^ (3 : ℕ) / x i ^ (3 : ℕ) := by
          rw [zpow_neg]
          field_simp [hx.ne']

/-- Helper for Theorem 5.4.7.13: each coordinate logarithmic barrier is standard
self-concordant on its coordinate-positive half-space. -/
private theorem coordinateNegLog_isStandardSelfConcordantOn
    (i : Fin n) :
    IsStandardSelfConcordantOn {x : Eₙ | 0 < x i} (fun x : Eₙ ↦ -Real.log (x i)) := by
  refine
    { isOpen_domain := coordinatePositiveSet_isOpen (n := n) i
      contDiffOn := coordinateNegLog_contDiffOn (n := n) i
      convexOn := ?_
      third_deriv_bound := ?_ }
  · have hC2 :
        ContDiffOn ℝ 2 (fun x : Eₙ ↦ -Real.log (x i)) {x : Eₙ | 0 < x i} :=
      (coordinateNegLog_contDiffOn (n := n) i).of_le (by norm_num)
    refine
      (convexOn_iff_hessian_quadratic_form_nonneg
        (coordinatePositiveSet_isOpen (n := n) i)
        (coordinatePositiveSet_convex (n := n) i) hC2).2 ?_
    intro x hx u
    rw [real_inner_comm, coordinateNegLog_hessianQuadraticForm_eq (n := n) i hx]
    positivity
  · intro x hx u
    rw [coordinateNegLog_thirdDirectionalDerivative_eq (n := n) i hx,
      coordinateNegLog_hessianLocalNorm_eq_abs_div (n := n) i hx]
    have hx0 : 0 < x i := hx
    have habs :
        |(-2 : ℝ) * u i ^ (3 : ℕ) / x i ^ (3 : ℕ)| = 2 * (|u i| / x i) ^ (3 : ℕ) := by
      have hx3 : 0 < x i ^ (3 : ℕ) := by positivity
      have htwo : |(-2 : ℝ)| = 2 := by norm_num
      calc
        |(-2 : ℝ) * u i ^ (3 : ℕ) / x i ^ (3 : ℕ)|
            = 2 * |u i| ^ (3 : ℕ) / x i ^ (3 : ℕ) := by
                rw [abs_div, abs_mul, htwo, abs_of_pos hx3, abs_pow]
        _ = 2 * (|u i| / x i) ^ (3 : ℕ) := by
              rw [div_pow, div_eq_mul_inv]
              ring
    rw [habs]
    simp [one_mul, mul_comm]

/-- Helper for Theorem 5.4.7.13: each coordinate logarithmic barrier is a `1`-self-concordant
barrier on its coordinate-positive half-space. -/
private theorem coordinateNegLog_isSelfConcordantBarrierOnWith
    (i : Fin n) :
    IsSelfConcordantBarrierOnWith {x : Eₙ | 0 < x i} 1 (fun x : Eₙ ↦ -Real.log (x i)) := by
  refine
    { toIsStandardSelfConcordantOn := coordinateNegLog_isStandardSelfConcordantOn (n := n) i
      barrier_parameter_bound := ?_ }
  intro x hx u
  have hdiff : DifferentiableAt ℝ (fun y : Eₙ ↦ -Real.log (y i)) x := by
    exact
      ((coordinateNegLog_contDiffOn (n := n) i).contDiffAt
        ((coordinatePositiveSet_isOpen (n := n) i).mem_nhds hx)).differentiableAt (by norm_num)
  have hgrad :
      inner ℝ (gradient (fun y : Eₙ ↦ -Real.log (y i)) x) u = -u i / x i := by
    calc
      inner ℝ (gradient (fun y : Eₙ ↦ -Real.log (y i)) x) u
          = fderiv ℝ (fun y : Eₙ ↦ -Real.log (y i)) x u := by
              exact inner_gradient_left
      _ = lineDeriv ℝ (fun y : Eₙ ↦ -Real.log (y i)) x u := by
            symm
            exact hdiff.lineDeriv_eq_fderiv
      _ = deriv (directionalSlice (fun y : Eₙ ↦ -Real.log (y i)) x u) 0 := by
            rfl
      _ = -u i / x i := by
            rw [coordinateNegLog_directionalSlice_deriv]
            simp [div_eq_mul_inv]
  have hquad :
      inner ℝ u (hessian (fun y : Eₙ ↦ -Real.log (y i)) x u) =
        u i ^ (2 : ℕ) / x i ^ (2 : ℕ) :=
    coordinateNegLog_hessianQuadraticForm_eq (n := n) i hx
  have hquad' : u i ^ (2 : ℕ) / x i ^ (2 : ℕ) = (u i / x i) ^ (2 : ℕ) := by
    rw [div_pow]
  rw [hgrad, hquad]
  rw [hquad']
  have hexpr :
      2 * (-u i / x i) - (u i / x i) ^ (2 : ℕ) = 1 - (u i / x i + 1) ^ (2 : ℕ) := by
    ring
  rw [hexpr]
  exact sub_le_self _ (sq_nonneg _)

/-- Helper for Theorem 5.4.7.13: every constant function is a `0`-self-concordant barrier on the
whole space. -/
private theorem constant_isSelfConcordantBarrierOnWith_univ
    (c : ℝ) :
    IsSelfConcordantBarrierOnWith (Set.univ : Set Eₙ) 0 (fun _ : Eₙ ↦ c) := by
  have hself :
      IsSelfConcordantOnWith (Set.univ : Set Eₙ) 0 (fun _ : Eₙ ↦ c) := by
    simpa [quadraticAffineObjective] using
      (quadraticAffineObjective_isSelfConcordantOnWith_zero
        c (0 : Eₙ) (0 : Eₙ →L[ℝ] Eₙ) ContinuousLinearMap.isPositive_zero)
  refine
    { toIsStandardSelfConcordantOn := hself.of_le (by norm_num)
      barrier_parameter_bound := ?_ }
  intro x hx u
  have hzero_selfAdjoint :
      IsSelfAdjoint (0 : Eₙ →L[ℝ] Eₙ) := by
    simp
  have hgrad :
      gradient (fun _ : Eₙ ↦ c) = fun _ : Eₙ ↦ (0 : Eₙ) := by
    simpa [quadraticAffineObjective] using
      quadraticAffineObjective_gradient_eq c (0 : Eₙ) (0 : Eₙ →L[ℝ] Eₙ) hzero_selfAdjoint
  have hhess :
      hessian (fun _ : Eₙ ↦ c) x = 0 := by
    simpa [quadraticAffineObjective] using
      quadraticAffineObjective_hessian_eq c (0 : Eₙ) (0 : Eₙ →L[ℝ] Eₙ) hzero_selfAdjoint x
  rw [hgrad, hhess]
  simp

/-- Helper for Theorem 5.4.7.13: the finite coordinate logarithmic barrier on `s` is the
weighted sum of the coordinate `-log` terms. -/
private def coordinateSubsetLogBarrier (s : Finset (Fin n)) : Eₙ → ℝ :=
  fun x : Eₙ ↦ (-1 : ℝ) * Finset.sum s (fun i : Fin n ↦ Real.log (x i))

/-- Helper for Theorem 5.4.7.13: a finite coordinate subfamily of `-log` terms gives a
`s.card`-self-concordant barrier on the corresponding coordinate-positive domain. -/
private theorem coordinateSubsetLogBarrier_isSelfConcordantBarrierOnWith
    (s : Finset (Fin n)) :
    IsSelfConcordantBarrierOnWith
      {x : Eₙ | ∀ i : Fin n, i ∈ s → 0 < x i}
      (s.card : NNReal)
      (coordinateSubsetLogBarrier (n := n) s) := by
  induction s using Finset.induction_on with
  | empty =>
      -- The empty sum is the constant zero barrier on the whole space.
      have hempty :
          coordinateSubsetLogBarrier (n := n) (∅ : Finset (Fin n)) = fun _ : Eₙ ↦ (0 : ℝ) := by
        funext x
        simp [coordinateSubsetLogBarrier]
      simpa [hempty] using constant_isSelfConcordantBarrierOnWith_univ (n := n) 0
  | @insert i s hi ih =>
      have hcoord :
          IsSelfConcordantBarrierOnWith
            {x : Eₙ | 0 < x i}
            1
            (fun x : Eₙ ↦ -Real.log (x i)) := by
        -- This coordinate summand is the one-dimensional logarithmic barrier on the `i`th axis.
        exact coordinateNegLog_isSelfConcordantBarrierOnWith (n := n) i
      have hdom :
          {x : Eₙ | ∀ j : Fin n, j ∈ s → 0 < x j} ∩ {x : Eₙ | 0 < x i} =
            {x : Eₙ | ∀ j : Fin n, j ∈ insert i s → 0 < x j} := by
        -- Intersecting the prior domain with the new coordinate constraint matches `insert`.
        ext x
        constructor
        · intro hx j hj
          rcases hx with ⟨hs, hiPos⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hiPos
          · exact hs j hj'
        · intro hx
          refine ⟨?_, ?_⟩
          · intro j hj
            exact hx j (Finset.mem_insert_of_mem hj)
          · exact hx i (Finset.mem_insert_self i s)
      have hfun :
          coordinateSubsetLogBarrier (n := n) s +
              (fun x : Eₙ ↦ -Real.log (x i)) =
            coordinateSubsetLogBarrier (n := n) (insert i s) := by
        -- Adding the new coordinate term recovers the enlarged finite sum.
        funext x
        simp [coordinateSubsetLogBarrier, Finset.sum_insert, hi]
      have hparam :
          (s.card : NNReal) + 1 = ((insert i s).card : NNReal) := by
        norm_num [Finset.card_insert_of_notMem hi]
      -- Add the new coordinate barrier to the inductive barrier family.
      simpa [hdom, hfun, hparam] using ih.add hcoord


/-- Helper for Theorem 5.4.7.13: summing the coordinate `-log` terms over all coordinates
recovers the ambient logarithmic barrier. -/
private theorem fullCoordinateSubsetLogBarrier_eq_standardLogarithmicBarrierAmbient :
    coordinateSubsetLogBarrier (n := n) (Finset.univ : Finset (Fin n)) =
      standardLogarithmicBarrierAmbient n := by
  -- Normalize the finite-sum barrier presentation to the ambient barrier formula pointwise.
  funext x
  unfold coordinateSubsetLogBarrier standardLogarithmicBarrierAmbient
  ring

theorem standardLogarithmicBarrierAmbient_isSelfConcordantBarrierOn_positiveOrthant :
    IsSelfConcordantBarrierOnWith (Xₙ : Set Eₙ) (n : NNReal)
      (standardLogarithmicBarrierAmbient n) := by
  have hdom :
      {x : Eₙ | ∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → 0 < x i} = (Xₙ : Set Eₙ) := by
    ext x
    simp [EuclideanSpace.mem_positiveOrthant_iff]
  have hfun :
      coordinateSubsetLogBarrier (n := n) (Finset.univ : Finset (Fin n)) =
        standardLogarithmicBarrierAmbient n :=
    fullCoordinateSubsetLogBarrier_eq_standardLogarithmicBarrierAmbient (n := n)
  -- Specialize the finite-coordinate barrier family to the full coordinate set.
  simpa [hdom, hfun, Finset.card_univ, Fintype.card_fin] using!
    coordinateSubsetLogBarrier_isSelfConcordantBarrierOnWith (n := n) (s := Finset.univ)
