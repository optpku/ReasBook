/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Explicit.Receipt

/-! Theorem 7.22. Keep the numerical constants in the denominator-clearing
argument of Exercise 1.9. All denominator widths are charged simultaneously,
but the numerator of any one entry needs only the remaining bits. -/
namespace Explicit722.Constants
open EllipsoidCut EllipsoidCut.Grid EncodingSize
variable {m n d L : ℕ}

def Scaled (d L : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, (z:ℝ) = (d:ℝ)*(q:ℝ) ∧ z.natAbs ≤ 2^L

def Integral (d L : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  (∀ i j, Scaled d L (A i j)) ∧ ∀ i, Scaled d L (b i)

lemma clear_list {α : Type} [Fintype α] (q : α → ℚ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(∑ i, rational (q i)) ∧
      ∀ i, Scaled d (∑ j, rational (q j)) (q i) := by
  let D := ∏ i, (q i).den
  let t := ∑ i, (q i).den.size
  let u := ∑ i, (q i).num.natAbs.size
  have ht : D ≤ 2^t := by
    unfold t
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun i _ => (Nat.lt_size_self _).le
  have hu : t+u ≤ ∑ i, rational (q i) := by
    unfold t u
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [rational_eq]
    omega
  refine ⟨D,Finset.prod_pos (fun i _ => (q i).den_pos),
    ht.trans (Nat.pow_le_pow_right (by decide) (le_trans (Nat.le_add_right _ _) hu)),fun i => ?_⟩
  have hd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  obtain ⟨k,hk⟩ := hd
  have hle : k ≤ D := hk.symm ▸ Nat.le_mul_of_pos_left k (q i).den_pos
  have hn : (q i).num.natAbs.size ≤ u :=
    Finset.single_le_sum (f:=fun j => (q j).num.natAbs.size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  refine ⟨(k:ℤ)*(q i).num,?_,?_⟩
  · have e : ((q i).num:ℝ) = ((q i).den:ℝ) * (q i:ℝ) := by
      exact_mod_cast (Rat.den_mul_eq_num (q i)).symm
    rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,e]
    ring
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hu)
    rw [pow_add]
    exact Nat.mul_le_mul (hle.trans ht)
      ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hn))

lemma clear_system (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^length A b ∧ Integral d (length A b) A b := by
  let q : (Fin m × Fin n) ⊕ Fin m → ℚ := Sum.elim (fun ij => A ij.1 ij.2) b
  have he : ∑ i, rational (q i) = length A b := by
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,q,Sum.elim_inl,Sum.elim_inr,
      length,UniformEllipsoidAlgorithm.rational_linear_system_encoding_size,
      UniformEllipsoidAlgorithm.rational_matrix_encoding_size,rationalVector_eq_sum]
  obtain ⟨k,hk,hd,hw⟩ := clear_list q
  rw [he] at hd hw
  exact ⟨k,hk,hd,fun i j => hw (.inl (i,j)),fun i => hw (.inr i)⟩

lemma Scaled.neg {x : ℚ} (h : Scaled d L x) : Scaled d L (-x) := by
  obtain ⟨z,hz,hw⟩ := h
  exact ⟨-z,by simp [hz],by simpa using hw⟩

lemma Scaled.double {x : ℚ} (h : Scaled d L x) : Scaled (2*d) (L+1) x := by
  obtain ⟨z,hz,hw⟩ := h
  refine ⟨2*z,by push_cast; rw [hz]; ring,?_⟩
  rw [Int.natAbs_mul,pow_succ]
  change 2*z.natAbs ≤ _
  omega

lemma zero (d L : ℕ) : Scaled d L 0 := ⟨0,by simp,by simp⟩
lemma one (h : d ≤ 2^L) : Scaled d L 1 := ⟨d,by simp,by simpa using h⟩

lemma section_integral {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (h : Integral d L A b) (hd : d ≤ 2^L) :
    Integral (2*d) (L+1) (Truncate.matrix (Truncate.homogenize A b))
      (Truncate.right 0 0) := by
  have half : Scaled (2*d) (L+1) (1/2) :=
    ⟨d,by push_cast; ring,by simp only [Int.natAbs_natCast,pow_succ]; omega⟩
  constructor
  · intro i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Truncate.matrix,Matrix.of_apply,Fin.append_left]
      refine Fin.addCases (fun r => ?_) (fun r => ?_) k
      · rw [Homogeneous.signs,Fin.append_left,Pi.single_apply]
        split <;> [exact half; exact zero _ _]
      · rw [Homogeneous.signs,Fin.append_right,Pi.single_apply]
        split <;> [exact half.neg; exact zero _ _]
    · simp only [Truncate.matrix,Matrix.of_apply,Fin.append_right]
      apply Scaled.double
      refine Fin.cases ?_ (fun r => ?_) k
      · refine Fin.cases ?_ (fun s => ?_) j
        · exact (one hd).neg
        · exact zero _ _
      · refine Fin.cases ?_ (fun s => ?_) j
        · exact (h.2 r).neg
        · exact h.1 r s
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Truncate.right,Fin.append_left,pow_zero]
      exact (one hd).double
    · rw [Truncate.right,Fin.append_right]
      exact zero _ _

end Explicit722.Constants
