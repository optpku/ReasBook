/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelRate

/-! Track one simultaneous denominator and a magnitude bound through
coordinate substitution. The exponent grows additively. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery
open scoped Matrix
variable {n t u d e : ℕ} {x y : ℚ} {q : Vec n}

def Small (t d : ℕ) (x : ℚ) := (∃ z : ℤ, (d:ℚ)*x = z) ∧ |(x:ℝ)| ≤ 2^t

def Height (t : ℕ) (q : Vec n) (b : ℚ) :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^t ∧ (∀ i, Small t d (q i)) ∧ Small t d b

lemma Small.mono (h : Small t d x) (a : t ≤ u) : Small u d x :=
  ⟨h.1,h.2.trans (pow_le_pow_right₀ (by norm_num) a)⟩

lemma Height.mono (h : Height t q x) (a : t ≤ u) : Height u q x := by
  obtain ⟨d,hd,hl,hq,hx⟩ := h
  exact ⟨d,hd,hl.trans (Nat.pow_le_pow_right (by decide) a),
    fun i => (hq i).mono a,hx.mono a⟩

lemma Small.mul (h : Small t d x) (g : Small u e y) : Small (t+u) (d*e) (x*y) := by
  obtain ⟨⟨z,hz⟩,hx⟩ := h
  obtain ⟨⟨v,hv⟩,hy⟩ := g
  constructor
  · refine ⟨z*v,?_⟩
    rw [Nat.cast_mul,Int.cast_mul,← hz,← hv]
    ring
  · rw [Rat.cast_mul,abs_mul,pow_add]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

lemma Small.sub (h : Small t d x) (g : Small t d y) : Small (t+1) d (x-y) := by
  obtain ⟨⟨z,hz⟩,hx⟩ := h
  obtain ⟨⟨v,hv⟩,hy⟩ := g
  refine ⟨⟨z-v,by rw [mul_sub,hz,hv,Int.cast_sub]⟩,?_⟩
  rw [Rat.cast_sub,pow_succ,mul_two]
  exact (abs_sub _ _).trans (add_le_add hx hy)

lemma one_small (t d : ℕ) : Small t d 1 :=
  ⟨⟨d,by simp⟩,by simpa using one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=t)⟩

lemma zero_small (t d : ℕ) : Small t d 0 := ⟨⟨0,by simp⟩,by simp⟩

lemma sum_small (h : ∀ i, Small t d (q i)) : Small (t+n) d (∑ i, q i) := by
  choose z hz using fun i => (h i).1
  refine ⟨⟨∑ i, z i,by simp only [Finset.mul_sum,hz,Int.cast_sum]⟩,?_⟩
  rw [Rat.cast_sum,pow_add,mul_comm]
  have hle : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (fun i _ => (h i).2))
  simpa using mul_le_mul_of_nonneg_right hle (show (0:ℝ) ≤ 2^t by positivity)

lemma row_height (h : rationalVector q+rational x ≤ t) : Height t q x := by
  let a : Vec (n+1) := Fin.cons x q
  have ha : rationalVector a ≤ t := by
    simpa [a,rationalVector_eq_sum,Fin.sum_univ_succ,add_comm] using h
  have hs (i) : Small t (denom a) (a i) :=
    ⟨clears_self a i,abs_le_pow ((coord_bits _ i).trans ha)⟩
  exact ⟨_,denom_pos a,(denom_le a).trans (Nat.pow_le_pow_right (by decide) ha),
    fun i => by simpa [a] using hs i.succ,by simpa [a] using hs 0⟩

lemma vec_height (h : rationalVector q ≤ t) : Height t q 0 :=
  ⟨_,denom_pos q,(denom_le q).trans (Nat.pow_le_pow_right (by decide) h),
    fun i => ⟨clears_self q i,abs_le_pow ((coord_bits _ i).trans h)⟩,zero_small _ _⟩

def unitsCost (t : ℕ) := t+2*(t+1)+1

lemma Height.bits (h : Height t q x) :
    rationalVector q ≤ n*unitsCost t ∧ rational x ≤ unitsCost t := by
  obtain ⟨d,hd,hl,hq,hx⟩ := h
  have he : d < 2^(t+1) := hl.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact ⟨vec_le (fun i => fraction_width hd he (hq i).1 (hq i).2),
    fraction_width hd he hx.1 hx.2⟩

end EllipsoidCut.Grid.ShapePanel
