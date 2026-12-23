/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_1.Barrier
import ReasLib.Analysis.Convex.ClosedLogBarrier

/-!
# Closed epigraph and nondegenerate Hessian for ellipsoid barriers

The continuous extension of the exponential of the negative barrier is
the product of the slacks with det H · t + det H · log(det H).
No continuity of log at zero is needed.
-/

noncomputable section

namespace EllipsoidBarrier

open Matrix StrictPositiveSemidefiniteCone
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

theorem nonneg_on_closure {D : Set X} {g : X → ℝ} (hg : Continuous g)
    (h : ∀ x ∈ D, 0 < g x) {x : X} (hx : x ∈ closure D) : 0 ≤ g x :=
  closure_minimal (s := D) (t := {y | 0 ≤ g y}) (fun y hy => (h y hy).le)
    (isClosed_le continuous_const hg) hx

theorem closed [Fintype ι] {D : Set X} {ν : NNReal} {f : X → ℝ}
    (hb : IsSelfConcordantBarrierOnWith D ν f)
    (H : X →ₗ[ℝ] SymmMat) (t : X →ₗ[ℝ] ℝ) (s : ι → X → ℝ)
    (hs : ∀ i, Continuous (s i))
    (hmem : ∀ x ∈ D, H x ∈ (𝕊^n₊₊ : Set SymmMat) ∧
      0 < t x - logDetBarrierAmbient n (H x) ∧ ∀ i, 0 < s i x)
    (heq : ∀ x ∈ D, f x = logDetBarrierAmbient n (H x) -
      Real.log (t x - logDetBarrierAmbient n (H x)) - ∑ i, Real.log (s i x))
    (hrev : ∀ x ∈ closure D, H x ∈ (𝕊^n₊₊ : Set SymmMat) →
      0 < t x - logDetBarrierAmbient n (H x) → (∀ i, 0 < s i x) → x ∈ D) :
    ClosedConvexFunction (fenchelPrimalExtension D f) := by
  let d (x : X) := (H x : Mat).det
  let q (x : X) := t x - logDetBarrierAmbient n (H x)
  have hd : Continuous d := by
    let B : X →ₗ[ℝ] Mat := (𝕊^n).subtype.comp H
    exact B.continuous_of_finiteDimensional.matrix_det
  have hg : Continuous (fun x => d x * q x * ∏ i, s i x) := by
    have hs' : Continuous (fun x => ∏ i, s i x) := continuous_finset_prod _ (fun i _ => hs i)
    have hcont := (hd.mul t.continuous_of_finiteDimensional).add (Real.continuous_mul_log.comp hd)
    have hq : Continuous (fun x => d x * q x) := by
      simpa only [q, logDetBarrierAmbient_apply, sub_neg_eq_add, mul_add, Function.comp_def, d]
        using! hcont
    exact hq.mul hs'
  apply hb.toIsStandardSelfConcordantOn.convexOn.closedConvexFunction_of_neg_log hg
  · intro x hx
    obtain ⟨hX,hq,hi⟩ := hmem x hx
    have hdx : 0 < d x := (strictPositiveSemidefiniteCone_posDef ⟨H x,hX⟩).det_pos
    have hqx : 0 < q x := hq
    have hp : 0 < ∏ i, s i x := Finset.prod_pos fun i _ => hi i
    refine ⟨mul_pos (mul_pos hdx hqx) hp, ?_⟩
    rw [heq x hx, Real.log_mul (mul_pos hdx hqx).ne' hp.ne',
      Real.log_mul hdx.ne' hqx.ne', Real.log_prod (fun i _ => (hi i).ne')]
    change -Real.log (d x) - Real.log (q x) - _ = _
    ring
  · intro x hx hpos
    have hps : H x ∈ (𝕊^n₊ : Set SymmMat) := by
      apply (mem_positiveSemidefiniteCone_iff_inner_nonneg _).mpr
      intro u
      let b : X →ₗ[ℝ] ℝ := ((innerₗ E).flip u).comp ((atPoint u).comp H)
      have hnonneg : D ⊆ {y | 0 ≤ b y} := by
        intro y hy
        exact (mem_positiveSemidefiniteCone_iff_inner_nonneg _).mp
          (strictPositiveSemidefiniteCone_posDef ⟨H y, (hmem y hy).1⟩).posSemidef u
      exact closure_minimal hnonneg
        (isClosed_le continuous_const b.continuous_of_finiteDimensional) hx
    have hpd := (mem_positiveSemidefiniteCone_iff _).mp hps
    have hdne : d x ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hpos.ne').1).1
    have hX : H x ∈ (𝕊^n₊₊ : Set SymmMat) :=
      mem_strictPositiveSemidefiniteCone_of_posDef
        (hpd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr hdne)))
    have hi (i : ι) : 0 < s i x := by
      have hle := nonneg_on_closure (hs i) (fun y hy => (hmem y hy).2.2 i) hx
      exact lt_of_le_of_ne hle
        ((Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hpos.ne').2 i (Finset.mem_univ i)).symm)
    have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => hi i)
    have hdx : 0 < d x := (strictPositiveSemidefiniteCone_posDef ⟨H x,hX⟩).det_pos
    exact hrev x hx hX (pos_of_mul_pos_right (pos_of_mul_pos_left hpos hp.le) hdx.le) hi

/-- A scalar affine function bounded below on the whole line is constant. -/
theorem slope_zero {x y : ℝ} (h : ∀ t : ℝ, 0 ≤ x + t * y) : y = 0 := by
  by_contra hne
  have ht := h ((-x - 1) / y)
  rw [div_mul_cancel₀ _ hne] at ht
  linarith

open scoped MatrixOrder in
/-- No whole affine line can lie inside the positive cone. -/
theorem shape_zero {H K : SymmMat}
    (h : ∀ t : ℝ, H + t • K ∈ (𝕊^n₊₊ : Set SymmMat)) : K = 0 := by
  have hz (u : E) : inner ℝ (atPoint u K) u = 0 := by
    refine slope_zero (x := inner ℝ (atPoint u H) u) (fun t => ?_)
    have hm := (strictPositiveSemidefiniteCone_posDef ⟨_, h t⟩).posSemidef
    have hh : 0 ≤ inner ℝ (atPoint u (H + t • K)) u :=
      (mem_positiveSemidefiniteCone_iff_inner_nonneg _).mp hm u
    rwa [map_add, map_smul, inner_add_left, real_inner_smul_left] at hh
  have hK : (K : Mat).PosSemidef :=
    (mem_positiveSemidefiniteCone_iff_inner_nonneg K).mpr (fun u => (hz u).ge)
  have hneg : (-(K : Mat)).PosSemidef := by
    apply (mem_positiveSemidefiniteCone_iff_inner_nonneg (-K)).mpr
    intro u
    change 0 ≤ inner ℝ (atPoint u (-K)) u
    rw [map_neg, inner_neg_left, hz, neg_zero]
  exact Subtype.ext (le_antisymm (neg_nonneg.mp hneg.nonneg) hK.nonneg)

/-- A line of centers trapped in a fixed ball has zero velocity. -/
theorem bounded_zero {v w : X} {b : ℝ} (h : ∀ t : ℝ, ‖v + t • w‖ ≤ b) : w = 0 := by
  by_contra hw
  have hn := norm_pos_iff.mpr hw
  let t := (b + ‖v‖ + 1) / ‖w‖
  have ht : ‖t • w‖ ≤ b + ‖v‖ := by
    simpa only [add_sub_cancel_left] using
      (norm_sub_le (v + t • w) v).trans (add_le_add (h t) le_rfl)
  rw [norm_smul, Real.norm_eq_abs] at ht
  have hle := (mul_le_mul_of_nonneg_right (le_abs_self t) hn.le).trans ht
  dsimp only [t] at hle
  rw [div_mul_cancel₀ _ hn.ne'] at hle
  linarith

theorem epigraph_zero {H K : SymmMat} {u v : ℝ}
    (h : ∀ t : ℝ, H + t • K ∈ (𝕊^n₊₊ : Set SymmMat) ∧
      0 < (u + t * v) - logDetBarrierAmbient n (H + t • K)) : K = 0 ∧ v = 0 := by
  have hK := shape_zero (fun t => (h t).1)
  refine ⟨hK, slope_zero (x := u - logDetBarrierAmbient n H) ?_⟩
  intro t
  have ht := (h t).2
  rw [hK, smul_zero, add_zero] at ht
  linarith

end EllipsoidBarrier

end
