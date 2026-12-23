/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Lemma_7_10

/-! # The stationary estimate and the domain of a fixed argmax -/

noncomputable section

open scoped Gradient HessianLocalNorm SelfConcordantAuxiliaryFunction
open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (Q : Set E) (F : E → ℝ) (β : {β : ℝ // 0 < β})

theorem supportFunctionApproximationStationaryUnperturbedTiltedObjective_gap_ge_omega
    {s : StrongDual ℝ E} {x y : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_int : x ∈ interior Q)
    (hy_int : y ∈ interior Q)
    (hstationary : ∇ (fun z : E ↦ (β : ℝ) * F z - s z) x = 0) :
    ((β : ℝ) * F y - s y) - ((β : ℝ) * F x - s x) ≥
      (β : ℝ) *
        ω (selfConcordantOmegaArg (1 : NNReal)
          ‖y - x‖[F; x]
          (by
            simpa using
              neg_one_lt_selfConcordantUnit_of_nonneg
                (hessianLocalNorm_nonneg F x (y - x)))) := by
  have hs := (inferInstance : IsStandardSelfConcordantOn (interior Q) F)
  have hf : DifferentiableAt ℝ F x :=
    (hs.contDiffOn.differentiableOn (by decide) x hx_int).differentiableAt
      (isOpen_interior.mem_nhds hx_int)
  have hd : HasFDerivAt (fun z => (β : ℝ) * F z - s z)
      ((β : ℝ) • fderiv ℝ F x - s) x :=
    (hf.hasFDerivAt.const_smul (β : ℝ)).sub s.hasFDerivAt
  have he := inner_gradient_left (𝕜 := ℝ)
    (f := fun z => (β : ℝ) * F z - s z) (x := x) (y := y - x)
  rw [hstationary, inner_zero_left, hd.fderiv, sub_apply,
    smul_apply, smul_eq_mul, ← inner_gradient_left, map_sub s] at he
  have ht := (hs.gradient_and_taylor_lower_bounds_of_mem one_ne_zero hx_int hy_int).2
  simp only [dif_neg one_ne_zero, NNReal.coe_one, one_pow, div_one, one_mul] at ht
  linarith only [he, mul_le_mul_of_nonneg_left ht β.2.le]

namespace FixedArgmax

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def P : Set Plane := {z | z = 0 ∨ (0 < z 0 ∧ z 1 = 1)}
private def a : Plane := !₂[-1, 0]
private def b : Plane := !₂[0, 1]
private def one : {r : ℝ // 0 < r} := ⟨1, by norm_num⟩
private def dual := InnerProductSpace.toDual ℝ Plane
private def val (y : Plane) := Uβ P (fun _ => 0) 0 one (dual y)

private theorem pair (t : ℝ) (z : Plane) : dual (a + t • b) z = -z 0 + t * z 1 := by
  simp [dual, InnerProductSpace.toDual_apply_apply, a, b, PiLp.inner_apply, Fin.sum_univ_two]

private theorem top : 0 ∈ Argmaxβ P (fun _ => 0) one (dual a) := by
  rw [argmaxBeta_iff_score]
  refine ⟨Or.inl rfl, ?_⟩
  intro z hz
  have h : dual a z = -z 0 := by simpa using pair 0 z
  obtain rfl | ⟨hpos, _⟩ := hz
  · exact le_rfl
  · simp [h, hpos.le]

private theorem unique (z : Plane) (hz : z ∈ Argmaxβ P (fun _ => 0) one (dual a)) : z = 0 := by
  obtain ⟨hp, hu⟩ := (argmaxBeta_iff_score P _ _).mp hz
  rcases hp with rfl | ⟨hpos, _⟩
  · rfl
  have h : dual a z = -z 0 := by simpa using pair 0 z
  have he := hu 0 (Or.inl rfl)
  simp [h] at he
  exact (not_le.mpr hpos he).elim

private theorem sc : IsStandardSelfConcordantOn (interior (univ : Set Plane)) (fun _ => 0) := by
  rw [interior_univ]
  refine ⟨isOpen_univ, contDiffOn_const, convexOn_const 0 (convex_univ), ?_⟩
  intro x _ u
  have he : thirdDirectionalDerivative (fun _ : Plane => (0:ℝ)) x u = 0 := by
    change iteratedDeriv 3 (fun _ : ℝ => (0:ℝ)) 0 = 0
    simp
  rw [he, abs_zero]
  have hh := hessianLocalNorm_nonneg (fun _ : Plane => (0:ℝ)) x u
  positivity

private theorem right (t : ℝ) (ht : 0 < t) : t/2 ≤ val (a + t • b) := by
  let z : Plane := !₂[t/2, 1]
  have hz : z ∈ P := Or.inr ⟨half_pos ht,rfl⟩
  unfold val
  rw [Uβ_apply]
  simp only [map_zero, mul_zero, sub_zero, neg_zero, zero_add]
  have hbd : BddAbove ((fun u => dual (a + t • b) u) '' P) := by
    refine ⟨t, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    change dual (a + t • b) v ≤ t
    rcases hv with rfl | ⟨h₁, h₂⟩
    · simpa using ht.le
    rw [pair, h₂]
    linarith
  have hs : dual (a + t • b) z ≤ _ := le_csSup hbd ⟨z, hz, rfl⟩
  rw [pair, show z 0 = t/2 by rfl, show z 1 = 1 by rfl] at hs
  exact le_trans (by linarith : t/2 ≤ -(t/2) + t * 1) hs

/-- The maximizer at the unperturbed tilt is unique. Points of the ray near
its missing endpoint still give strictly positive right slopes. -/
theorem not_supportFunctionApproximationPullbackHasGradientAtOfFixedArgmax :
    ¬ ∀ (hatP Q : Set Plane) (F : Plane → ℝ) (x0 : Plane) (β : {β : ℝ // 0 < β})
      {s : StrongDual ℝ Plane} {x : Plane} [IsStandardSelfConcordantOn (interior Q) F],
      x ∈ Argmaxβ hatP F β s → (∀ u, u ∈ Argmaxβ hatP F β s → u = x) →
      hatP ⊆ interior Q →
      HasGradientAt (fun y => Uβ hatP F x0 β (dual y)) (x - x0) (dual.symm s) := by
  intro h
  letI := sc
  have hg := h P univ _ 0 one top unique (by simp)
  rw [sub_zero, LinearIsometryEquiv.symm_apply_apply] at hg
  let line := fun t : ℝ => a + t • b
  have hd : HasDerivAt line b 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
  have hv : HasGradientAt val 0 (line 0) := by rw [show line 0 = a by simp [line]]; exact hg
  have he : HasDerivAt (val ∘ line) 0 0 := by
    simpa using hv.hasFDerivAt.comp_hasDerivAt 0 hd
  have hzero : val a = 0 := by
    unfold val
    rw [supportFunctionApproximation_value_eq_of_memArgmax _ _ _ _ top]
    simp
  have hb : (1/2:ℝ) ≤ 0 := by
    apply ge_of_tendsto he.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [Function.comp_apply, zero_add, line, zero_smul, add_zero, hzero, sub_zero,
      smul_eq_mul]
    rw [le_inv_mul_iff₀ ht']
    linarith only [right t ht']
  norm_num at hb

end FixedArgmax
