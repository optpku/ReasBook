/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Body

/-! A comparison ellipsoid for a half ball. The iteration takes the true
minimum over the actual cut. The comparison is used only to bound its volume. -/
noncomputable section
namespace Exact722
open EllipsoidCut MeasureTheory Matrix
open scoped Matrix
variable {n : ℕ}

def cut (E : Body n) (a : V n) (b : ℝ) := E.carrier ∩ {x | a ⬝ᵥ x ≤ b}

private lemma square (v : V n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma direction {E : Body n} {a : V n} {b : ℝ}
    (h : b < a ⬝ᵥ E.center) (hne : (cut E a b).Nonempty) :
    ∃ v : V n, v ⬝ᵥ v = 1 ∧ ∀ x ∈ cut E a b, v ⬝ᵥ E.eval x ≤ 0 := by
  let u := a ᵥ* E.A⁻¹
  have neg (x) (hx : x ∈ cut E a b) : u ⬝ᵥ E.eval x < 0 := by
    unfold u
    rw [← dotProduct_mulVec, E.undo, dotProduct_sub]
    exact sub_neg.mpr (lt_of_le_of_lt hx.2 h)
  have pos : 0 < u ⬝ᵥ u := by
    refine (square u).lt_of_ne fun he => ?_
    have hu : u = 0 := by
      ext i
      have g : u i * u i ≤ u ⬝ᵥ u :=
        Finset.single_le_sum (f:=fun j => u j * u j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      nlinarith
    obtain ⟨x,hx⟩ := hne
    simpa [hu] using neg x hx
  refine ⟨(Real.sqrt (u ⬝ᵥ u))⁻¹ • u, ?_,fun x hx => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  · rw [smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg x hx).le

def stepSize (n : ℕ) : ℝ := (2 * ((n : ℝ)+1))⁻¹
def ratio (n : ℕ) : ℝ := (1 + stepSize n / 2)⁻¹

lemma step_bounds (n : ℕ) : 0 < stepSize n ∧ stepSize n ≤ 1 ∧ (n:ℝ)*stepSize n ≤ 1/2 := by
  unfold stepSize
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]), ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

lemma block (n : ℕ) : ratio n ^ (4*(n+1)) ≤ 2⁻¹ := by
  have ht := (step_bounds n).1
  rw [ratio, inv_pow]
  apply inv_anti₀ (by norm_num)
  refine le_trans ?_ (one_add_mul_le_pow (a:=stepSize n / 2) (by linarith) _)
  unfold stepSize
  push_cast
  field_simp
  linarith

private lemma scalar {t z w : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hz : z ≤ 0)
    (hz' : -1 ≤ z) (hw : w ≤ 1) :
    (1-t^2/2)^2 * (w + 2*(t*(z+1))*z + (t*(z+1))^2) ≤ 1 := by
  have hk : 0 ≤ t*(z+1) := mul_nonneg ht.le (by linarith)
  have hk' : t*(z+1) ≤ t := by nlinarith
  have hd : 0 ≤ 1-t^2/2 := by nlinarith
  have he : (1-t^2/2)^2 ≤ 1-t^2/2 := by nlinarith [sq_nonneg t]
  have hf : (1-t^2/2)^2*(1+t^2) ≤ 1 := by
    have ht2 : t^2 ≤ 1 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (t^2)) (show 0 ≤ 3-t^2 by linarith)]
  apply le_trans _ hf
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hk hz]

private lemma halfball {v y : V n} (hv : v ⬝ᵥ v = 1) (hy : y ⬝ᵥ y ≤ 1)
    (hz : v ⬝ᵥ y ≤ 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    let w := (1-t^2/2) • (y + (t*(v ⬝ᵥ y + 1)) • v)
    w ⬝ᵥ w ≤ 1 := by
  have h := square (y+v)
  simp only [add_dotProduct, dotProduct_add, hv, dotProduct_comm y v] at h
  have g := scalar ht ht' hz (by linarith) hy
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, add_dotProduct, dotProduct_add,
    hv, dotProduct_comm y v]
  convert g using 1
  ring

private def W (v : V n) (t : ℝ) : M n :=
  (1-t^2/2) • (1 + vecMulVec (t • v) v)

private lemma grow {v : V n} (hv : v ⬝ᵥ v = 1) :
    1 + stepSize n / 2 ≤ (W v (stepSize n)).det := by
  obtain ⟨ht,ht',hn⟩ := step_bounds n
  generalize stepSize n = t at *
  have he : replicateCol Unit (t • v) * replicateRow Unit v = vecMulVec (t • v) v := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec]
  rw [W,det_smul,Fintype.card_fin,← he,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul,hv,mul_one,sub_eq_add_neg]
  have hp : 1-t/4 ≤ (1 + -(t^2/2))^n := by
    refine le_trans ?_ (one_add_mul_le_pow (by nlinarith) n)
    nlinarith [mul_le_mul_of_nonneg_right hn ht.le]
  nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+t by linarith),
    mul_nonneg ht.le (sub_nonneg.mpr ht')]

theorem contraction {E F : Body n} {a : V n} {b : ℝ} (h : b < a ⬝ᵥ E.center)
    (hne : (cut E a b).Nonempty) (hf : Minimum (cut E a b) F) :
    volume F.carrier ≤ ENNReal.ofReal (ratio n) * volume E.carrier := by
  obtain ⟨v,hv,hz⟩ := direction h hne
  let t := stepSize n
  let s := 1-t^2/2
  have ht : 0 < t := (step_bounds n).1
  have hg : 1+t/2 ≤ (W v t).det := grow hv
  have hd : 0 < (W v t).det := by linarith
  let G : Body n := ⟨W v t * E.A, W v t *ᵥ E.q + (s*t) • v,
    by rw [det_mul]; exact mul_ne_zero hd.ne' E.nz⟩
  apply (hf.2 G ?_).trans
  · rw [G.volume_eq,E.volume_eq,← mul_assoc]
    apply mul_le_mul_left
    change ENNReal.ofReal |(W v t * E.A).det|⁻¹ ≤ _
    rw [det_mul,abs_mul,abs_of_pos hd,mul_inv,ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) hg)) _
  · intro x hx
    have e : G.eval x = s • (E.eval x + (t*(v ⬝ᵥ E.eval x+1)) • v) := by
      change (W v t * E.A) *ᵥ x + (W v t *ᵥ E.q + (s*t) • v) = _
      rw [← mulVec_mulVec, ← add_assoc, ← mulVec_add]
      change W v t *ᵥ E.eval x + _ = _
      rw [W,smul_mulVec,add_mulVec,one_mulVec,vecMulVec_mulVec]
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,op_smul_eq_mul,s]
      ring
    change G.eval x ⬝ᵥ G.eval x ≤ 1
    rw [e]
    exact halfball hv hx.1 (hz x hx) ht (step_bounds n).2.1

end Exact722
