/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Rounding

/-! Uniform bounds for stored ellipsoid data, independent of the cut normals. -/
namespace EllipsoidCut.Grid
open Matrix EncodingSize
open scoped Matrix
variable {n : ℕ}

/-- Whole part of each entry is bounded by 2^(2B+4t). -/
def magnitude (B t : ℕ) := 2*B + 4*t
def denominatorBits (n t : ℕ) := 4*n*precision n + 2*t + 1
def width (n B t : ℕ) := magnitude B t + 2*denominatorBits n t + 1

lemma width_mono {t u : ℕ} (h : t ≤ u) (n B : ℕ) : width n B t ≤ width n B u := by
  unfold width magnitude denominatorBits
  omega

lemma mesh_small (n t : ℕ) : mesh n t < 2^denominatorBits n (t+1) := by
  unfold mesh denominatorBits
  rw [pow_add (2:ℕ),pow_add (2:ℕ),pow_mul (2:ℕ) 2,show (2:ℕ)^2=4 by norm_num]
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n:=4*n*precision n))
    (show 0 < 4^(t+1) by positivity)
  omega

lemma fraction_width {x : ℚ} {D K L : ℕ} (hd : 0 < D) (hl : D < 2^L)
    (clear : ∃ z : ℤ, (D:ℚ)*x = z) (hx : |(x:ℝ)| ≤ 2^K) :
    rational x ≤ K + 2*L + 1 := by
  obtain ⟨z,hz⟩ := clear
  have hd' : 0 < (D:ℤ) := by exact_mod_cast hd
  have he : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity),mul_comm,hz]
  have hz' : (D:ℝ)*(x:ℝ) = z := by exact_mod_cast hz
  have hzn : z.natAbs < 2^(K+L) := by
    have h : |(z:ℝ)| < (2:ℝ)^(K+L) := by
      rw [← hz',abs_mul,abs_of_pos (by positivity : 0 < (D:ℝ)),pow_add,mul_comm]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx (by exact_mod_cast hl) (by positivity)
        (by positivity)
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hs := Nat.size_le.mpr hzn
  have ht := Nat.size_le.mpr hl
  rw [he,rational_eq,Rat.num_divInt,Rat.den_divInt,if_neg hd'.ne',Int.sign_eq_one_of_pos hd',
    one_mul,Int.natAbs_natCast]
  have ha := Nat.size_le_size (Int.natAbs_ediv_le_natAbs z ((D:ℤ).gcd z : ℤ))
  have hb := Nat.size_le_size (Nat.div_le_self D ((D:ℤ).gcd z))
  omega

lemma clear_quant {D : ℕ} (hd : 0 < D) (x : ℚ) :
    ∃ z : ℤ, (D:ℚ) * quant D x = z := by
  exact ⟨⌊x * D⌋,mul_div_cancel₀ _ (by positivity)⟩

lemma clear_rounded {D : ℕ} (hd : 0 < D) (Q : Mat n ℚ) (i j : Fin n) :
    ∃ z : ℤ, (D:ℚ) * rounded D Q i j = z := by
  obtain ⟨z,hz⟩ := clear_quant hd (Q i j)
  by_cases h : i = j
  · refine ⟨z - n,?_⟩
    simp only [rounded,Matrix.sub_apply,map_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,h,if_true,mul_one,mul_sub,Int.cast_sub,Int.cast_natCast]
    subst j
    rw [hz,mul_div_cancel₀ _ (by positivity)]
  · exact ⟨z,by simpa [rounded,h] using hz⟩

structure Good (B t : ℕ) (E : State n) : Prop where
  pos : (realMat E.Q).PosDef
  floor : Floor t (realMat E.Q)
  diag : ∀ i, realMat E.Q i i ≤ 2^magnitude B t
  center : ∀ i, |(E.c i : ℝ)| ≤ 2^magnitude B t
  grid : ∃ D : ℕ, 0 < D ∧ D < 2^denominatorBits n t ∧ clears D E.c ∧ ∀ i, clears D (E.Q i)

lemma initial (n B : ℕ) : Good B 0 (start n B) := by
  refine ⟨start_positive B,?_,?_,?_,1,by decide,?_,?_,?_⟩
  · intro v
    rw [start_matrix,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
    simp only [lower,pow_zero,inv_one,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg v) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  · intro i
    simp [start_matrix,magnitude,pow_mul,mul_comm 2 B]
  · intro i
    simp [start]
  · exact one_lt_pow₀ (by norm_num) (by unfold denominatorBits; omega)
  · intro i
    exact ⟨0,by simp [start]⟩
  · intro i j
    by_cases h : i = j
    · exact ⟨((2:ℤ)^B)^2,by simp [start,h]⟩
    · exact ⟨0,by simp [start,h]⟩

lemma axis (Q : M n) (i j : Fin n) :
    Pi.single i 1 ⬝ᵥ Q *ᵥ Pi.single j 1 = Q i j := by
  simp

lemma Good.matrix_bound {B t : ℕ} {E : State n} (h : Good B t E) (i j : Fin n) :
    |(E.Q i j : ℝ)| ≤ 2^magnitude B t := by
  have hc := cauchy h.pos (Pi.single i 1) (Pi.single j 1)
  rw [axis,axis,axis] at hc
  have h0 := form_nonneg h.pos (Pi.single j 1)
  rw [axis] at h0
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,pow_two ((2:ℝ)^_)]
  exact hc.trans (mul_le_mul (h.diag i) (h.diag j) h0 (by positivity))

lemma Good.encoding {B t : ℕ} {E : State n} (h : Good B t E) :
    (∀ i, rational (E.c i) ≤ width n B t) ∧
    (∀ i j, rational (E.Q i j) ≤ width n B t) := by
  obtain ⟨D,hd,hl,hc,hq⟩ := h.grid
  exact ⟨fun i => fraction_width hd hl (hc i) (h.center i),
    fun i j => fraction_width hd hl (hq i j) (h.matrix_bound i j)⟩

lemma vec_le {v : Vec n} {K : ℕ} (h : ∀ i, rational (v i) ≤ K) :
    rationalVector v ≤ n*K := by
  rw [rationalVector_eq_sum]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

lemma Good.query_size {B t : ℕ} {E : State n} (h : Good B t E) :
    rationalVector E.c ≤ n * width n B t := vec_le h.encoding.1

lemma Good.total_size {B t : ℕ} {E : State n} (h : Good B t E) :
    rationalVector E.c + (∑ i, rationalVector (E.Q i)) ≤ (n+1) * (n * width n B t) := by
  rw [Nat.succ_mul,add_comm]
  refine Nat.add_le_add ?_ h.query_size
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => vec_le (h.encoding.2 i))

lemma Good.step {B t : ℕ} {E : State n} (h : Good B t E) (hn : 1 < n)
    {a : Vec n} (ha : a ≠ 0) : Good B (t+1) (next t E a) := by
  obtain ⟨hp,hl,hu,_,keep⟩ := next_spec hn t E h.pos h.floor ha
  have hm : (2:ℝ)^magnitude B (t+1) = 2^magnitude B t * 16 := by
    rw [show magnitude B (t+1) = magnitude B t + 4 by unfold magnitude; omega,pow_add]
    norm_num
  have hd (i : Fin n) : realMat (next t E a).Q i i ≤ 8 * (2:ℝ)^magnitude B t := by
    have hx := hu (Pi.single i 1)
    rw [axis,axis] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (h.diag i) (by norm_num))
  refine ⟨hp,hl,fun i => ?_,fun i => ?_,mesh n t,mesh_pos hn t,mesh_small n t,?_,?_⟩
  · rw [hm]
    linarith only [hd i,show (0:ℝ) ≤ 2^magnitude B t by positivity]
  · have hx : FixedQuery.realVec E.c ∈ E.carrier := by
      intro v
      simpa using form_nonneg h.pos v
    have hs := keep _ hx le_rfl (Pi.single i 1)
    rw [axis,single_dotProduct,one_mul,Pi.sub_apply] at hs
    let M := (2:ℝ)^magnitude B t
    have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
    have he := hs.trans (hd i)
    change ((E.c i:ℝ) - ((next t E a).c i:ℝ))^2 ≤ 8*M at he
    have hh : |(E.c i:ℝ) - ((next t E a).c i:ℝ)| ≤ 4*M := by
      apply le_of_sq_le_sq _ (by unfold M; positivity)
      rw [sq_abs]
      nlinarith only [he,hM,mul_le_mul_of_nonneg_right hM (show 0 ≤ M by linarith)]
    rw [hm,abs_le]
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp (h.center i),hM]
  · intro i
    simp only [next,State.store_eq,Function.comp_apply]
    exact clear_quant (mesh_pos hn t) _
  · intro i j
    simp only [next,State.store_eq]
    exact clear_rounded (mesh_pos hn t) _ i j

end EllipsoidCut.Grid
