/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Truncation
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Feasibility

/-! Exact ellipsoids for Theorem 7.22. We work in inverse affine coordinates.
Maximizing the absolute determinant allows a compact feasible set including
singular matrices. The input ellipsoid rules them out at the optimum. -/
noncomputable section
namespace Exact722
open EllipsoidCut MeasureTheory Matrix
open scoped Matrix
variable {n : ℕ}

structure Body (n : ℕ) where
  A : M n
  q : V n
  nz : A.det ≠ 0

namespace Body
variable (E : Body n)
def eval (x : V n) := E.A *ᵥ x + E.q
def center := E.A⁻¹ *ᵥ (-E.q)
def carrier := {x | E.eval x ⬝ᵥ E.eval x ≤ 1}

lemma undo (x : V n) : E.A⁻¹ *ᵥ E.eval x = x - E.center := by
  rw [eval, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr E.nz),
    one_mulVec, center, mulVec_neg, sub_neg_eq_add]

lemma onto (y : V n) : E.eval (E.A⁻¹ *ᵥ (y - E.q)) = y := by
  rw [eval, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr E.nz),
    one_mulVec, sub_add_cancel]

lemma at_center : E.eval E.center = 0 := by
  simpa [center] using E.onto 0

lemma volume_eq :
    volume E.carrier = ENNReal.ofReal |E.A.det|⁻¹ * volume (ball (0 : V n) 1) := by
  have h : LinearMap.det E.A.toLin' ≠ 0 := by rw [LinearMap.det_toLin']; exact E.nz
  have e : E.carrier = E.A.toLin' ⁻¹' ((fun y => y + E.q) ⁻¹' ball (0 : V n) 1) := by
    ext x
    simp [carrier, eval, ball]
  rw [e, Measure.addHaar_preimage_linearMap volume h, measure_preimage_add_right,
    LinearMap.det_toLin', abs_inv]

end Body

lemma coord {y : V n} (h : y ⬝ᵥ y ≤ 1) (i : Fin n) : |y i| ≤ 1 := by
  have h' : y i * y i ≤ y ⬝ᵥ y :=
    Finset.single_le_sum (f:=fun j => y j * y j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le.mpr (by constructor <;> nlinarith)

def Minimum (S : Set (V n)) (E : Body n) : Prop :=
  S ⊆ E.carrier ∧ ∀ F : Body n, S ⊆ F.carrier → volume E.carrier ≤ volume F.carrier

private def fits (S : Set (V n)) (z : V n) : Set (M n × V n) :=
  {p | ∀ x ∈ S, let y := p.1 *ᵥ (x-z) + p.2; y ⬝ᵥ y ≤ 1}

private lemma compact_fits (S : Set (V n)) {z : V n} (hz : z ∈ interior S) :
    IsCompact (fits S z) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have closed : IsClosed (fits S z) := by
    unfold fits
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    simp only [dotProduct, Pi.add_apply, mulVec]
    fun_prop
  refine (((isCompact_Icc (a:=-(2/r)) (b:=2/r)).matrix).prod
    (isCompact_Icc (a:=fun _ : Fin n => (-1 : ℝ)) (b:=fun _ => 1))).of_isClosed_subset closed ?_
  rintro ⟨A,q⟩ hp
  have hq : q ⬝ᵥ q ≤ 1 := by simpa using hp z (interior_subset hz)
  refine ⟨?_, fun i => (abs_le.mp (coord hq i)).1, fun i => (abs_le.mp (coord hq i)).2⟩
  intro i j
  have hj : z + Pi.single j r ∈ S := by
    apply hd
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos hr]
    unfold r
    linarith
  have hu := coord (hp _ hj) i
  simp only [add_sub_cancel_left, mulVec_single, Pi.add_apply, Pi.smul_apply, col_apply,
    op_smul_eq_mul] at hu
  have ht := abs_le.mp (coord hq i)
  have hw := abs_le.mp hu
  change -(2/r) ≤ A i j ∧ A i j ≤ 2/r
  rw [← neg_div, div_le_iff₀ hr, le_div_iff₀ hr]
  constructor <;> nlinarith

theorem exists_minimum (E : Body n) {S : Set (V n)} (he : S ⊆ E.carrier)
    (hi : (interior S).Nonempty) : ∃ F, Minimum S F := by
  obtain ⟨z,hz⟩ := hi
  have test (G : Body n) (hg : S ⊆ G.carrier) : (G.A,G.eval z) ∈ fits S z := by
    intro x hx
    simpa [Body.eval, mulVec_sub, ← add_assoc] using
      (show G.eval x ⬝ᵥ G.eval x ≤ 1 from hg hx)
  obtain ⟨⟨A,q⟩,hp,hm⟩ := (compact_fits S hz).exists_isMaxOn ⟨_,test E he⟩
    (f:=fun p => |p.1.det|) continuous_fst.matrix_det.abs.continuousOn
  have maxdet (G : Body n) (hg : S ⊆ G.carrier) : |G.A.det| ≤ |A.det| := hm (test G hg)
  have ha := (abs_pos.mpr E.nz).trans_le (maxdet E he)
  refine ⟨⟨A,q-A *ᵥ z, abs_pos.mp ha⟩,?_,?_⟩
  · intro x hx
    have e : A *ᵥ x + (q-A *ᵥ z) = A *ᵥ (x-z) + q := by rw [mulVec_sub]; abel
    simpa only [Body.carrier, Set.mem_setOf_eq, Body.eval, e] using hp x hx
  · intro F hf
    rw [Body.volume_eq, Body.volume_eq]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (inv_anti₀ (abs_pos.mpr F.nz) (maxdet F hf))) _

end Exact722
