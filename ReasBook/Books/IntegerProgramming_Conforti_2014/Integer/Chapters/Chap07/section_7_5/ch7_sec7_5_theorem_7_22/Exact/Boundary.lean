/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Volume

/-! Boundary cases in the printed description. A nondegenerate enclosing
ellipsoid cannot minimize volume on a subset of a proper hyperplane.
For a violated row a scalar comparison detects exactly the flat cuts. -/
noncomputable section
namespace Exact722
open EllipsoidCut MeasureTheory Matrix
open scoped Matrix
variable {n m : ℕ}

lemma unit_volume (n : ℕ) :
    0 < volume (ball (0 : V n) 1) ∧ volume (ball (0 : V n) 1) ≠ ⊤ := by
  have hl := inner_volume (0 : V n) 0
  have hu := (initial_volume n 0).trans_lt ENNReal.ofReal_lt_top
  rw [start_eq,pow_zero] at hu
  rw [pow_zero,inv_one] at hl
  exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hl,hu.ne⟩

lemma square_pos {a : V n} (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  exact (mul_self_pos.mpr hi).trans_le
    (Finset.single_le_sum (f:=fun j => a j * a j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i))

theorem no_minimum {S : Set (V n)} {a : V n} {b : ℝ} (ha : a ≠ 0)
    (hs : ∀ x ∈ S, a ⬝ᵥ x = b) : ¬ ∃ F, Minimum S F := by
  rintro ⟨F,hF⟩
  let T : M n := 1 + vecMulVec a a
  have hd : T.det = 1 + a ⬝ᵥ a := by
    have e : replicateCol Unit a * replicateRow Unit a = vecMulVec a a := by
      ext i j
      simp [Matrix.mul_apply,vecMulVec]
    unfold T
    rw [← e,det_one_add_replicateCol_mul_replicateRow]
  have ht : 1 < T.det := by rw [hd]; linarith [square_pos ha]
  have hp : 0 < T.det := by linarith
  let G : Body n := ⟨F.A*T,F.q - F.A *ᵥ (b • a),
    by rw [det_mul]; exact mul_ne_zero F.nz hp.ne'⟩
  have incl : S ⊆ G.carrier := by
    intro x hx
    have he : G.eval x = F.eval x := by
      change (F.A*T) *ᵥ x + (F.q - F.A *ᵥ (b • a)) = F.A *ᵥ x + F.q
      unfold T
      rw [← mulVec_mulVec,add_mulVec,one_mulVec,vecMulVec_mulVec,hs x hx,
        show MulOpposite.op b • a = b • a by ext; simp [mul_comm],mulVec_add]
      abel
    change G.eval x ⬝ᵥ G.eval x ≤ 1
    rw [he]
    exact hF.1 hx
  have hg : |F.A.det| < |G.A.det| := by
    change _ < |(F.A*T).det|
    rw [det_mul, abs_mul, abs_of_pos hp]
    exact lt_mul_of_one_lt_right (abs_pos.mpr F.nz) ht
  apply (not_lt_of_ge (hF.2 G incl))
  rw [G.volume_eq,F.volume_eq]
  exact ENNReal.mul_lt_mul_left (unit_volume n).1.ne' (unit_volume n).2
    ((ENNReal.ofReal_lt_ofReal_iff (by have := abs_pos.mpr F.nz; positivity)).mpr
      (inv_strictAnti₀ (abs_pos.mpr F.nz) hg))

def gap (E : Body n) (a : V n) (b : ℝ) := a ⬝ᵥ E.center - b
def normal (E : Body n) (a : V n) := a ᵥ* E.A⁻¹

lemma normal_eq (E : Body n) (a x : V n) :
    normal E a ⬝ᵥ E.eval x = a ⬝ᵥ x - a ⬝ᵥ E.center := by
  rw [normal,← dotProduct_mulVec,E.undo,dotProduct_sub]

lemma flat_plane {E : Body n} {a : V n} {b : ℝ} (hv : b < a ⬝ᵥ E.center)
    (hd : normal E a ⬝ᵥ normal E a ≤ gap E a b ^ 2) :
    ∀ x ∈ cut E a b, a ⬝ᵥ x = b := by
  intro x hx
  have hx' : a ⬝ᵥ x ≤ b := hx.2
  have hy : E.eval x ⬝ᵥ E.eval x ≤ 1 := hx.1
  have hs (v : V n) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h := hs (normal E a + gap E a b • E.eval x)
  simp only [add_dotProduct, dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (E.eval x) (normal E a),normal_eq] at h
  have hm := mul_le_mul_of_nonneg_left hy (sq_nonneg (gap E a b))
  unfold gap at h hd hm
  apply le_antisymm hx'
  by_contra! hlt
  nlinarith only [h,hd,hm,mul_pos (sub_pos.mpr hv) (sub_pos.mpr hlt)]

theorem full_iff {E : Body n} {a : V n} {b : ℝ} (hv : b < a ⬝ᵥ E.center) :
    (interior (cut E a b)).Nonempty ↔ gap E a b ^ 2 < normal E a ⬝ᵥ normal E a := by
  constructor
  · intro hi
    by_contra! hd
    have ha : a ≠ 0 := by
      obtain ⟨x,hx⟩ := hi.mono interior_subset
      have ht := (flat_plane hv hd x hx).trans_lt hv
      intro h
      simp [h] at ht
    exact no_minimum ha (flat_plane hv hd) (exists_minimum E (fun _ hx => hx.1) hi)
  · intro hd
    let u := normal E a
    let d := gap E a b
    let r := (d + Real.sqrt (u ⬝ᵥ u))/2
    have hd0 : 0 < d := sub_pos.mpr hv
    have hsq : d^2 < u ⬝ᵥ u := hd
    have hu : 0 < u ⬝ᵥ u := (sq_nonneg _).trans_lt hsq
    have hlt : d < Real.sqrt (u ⬝ᵥ u) := (Real.lt_sqrt hd0.le).mpr hsq
    have hr : d < r := by unfold r; linarith
    have hr' : r^2 < u ⬝ᵥ u := by
      have : r < Real.sqrt (u ⬝ᵥ u) := by unfold r; linarith
      exact (Real.lt_sqrt (hd0.trans hr).le).mp this
    let y := (-r/(u ⬝ᵥ u)) • u
    let x := E.A⁻¹ *ᵥ (y - E.q)
    have he : E.eval x = y := E.onto y
    have hl : a ⬝ᵥ x < b := by
      have hn : u ⬝ᵥ E.eval x = a ⬝ᵥ x - a ⬝ᵥ E.center := normal_eq E a x
      rw [he] at hn
      unfold y at hn
      rw [dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hu.ne'] at hn
      unfold d gap at hr
      linarith
    have hy : E.eval x ⬝ᵥ E.eval x < 1 := by
      rw [he]
      unfold y
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
        div_mul_cancel₀ _ hu.ne',div_mul_eq_mul_div,div_lt_iff₀ hu]
      nlinarith
    have ho : IsOpen ({z | E.eval z ⬝ᵥ E.eval z < 1} ∩ {z | a ⬝ᵥ z < b}) := by
      exact (isOpen_lt (by simp only [Body.eval,mulVec,dotProduct,Pi.add_apply]; fun_prop)
        continuous_const).inter (isOpen_lt (by unfold dotProduct; fun_prop) continuous_const)
    refine ⟨x,interior_maximal ?_ ho ⟨hy,hl⟩⟩
    exact fun w hz => ⟨(show E.eval w ⬝ᵥ E.eval w < 1 from hz.1).le,
      (show a ⬝ᵥ w < b from hz.2).le⟩

end Exact722
