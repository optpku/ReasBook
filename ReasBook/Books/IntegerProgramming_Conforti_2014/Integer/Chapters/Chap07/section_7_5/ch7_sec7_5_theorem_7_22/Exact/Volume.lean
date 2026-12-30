/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Shrink

/-! Dyadic volume bounds and a strict integer cutoff. -/
noncomputable section
namespace Exact722
open EllipsoidCut MeasureTheory Matrix
open scoped Matrix
variable {n : ℕ}

def start (n B : ℕ) : Body n :=
  ⟨((2:ℝ)^B)⁻¹ • 1, 0, by rw [det_smul, det_one]; positivity⟩

lemma start_eq (n B : ℕ) : (start n B).carrier = ball 0 (2^B) := by
  ext x
  simp only [Body.carrier, Body.eval, start, ball, Set.mem_setOf_eq, smul_mulVec,
    one_mulVec, add_zero, sub_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]

def upper (n B : ℕ) := (B+1)*n
def lower (n b : ℕ) := (n+b)*n
def budget (n B b : ℕ) := 4*(n+1)*(upper n B + lower n b + 1)

lemma initial_volume (n B : ℕ) :
    volume (start n B).carrier ≤ ENNReal.ofReal (2^upper n B) := by
  let R := (2:ℝ)^B
  have bounds : (start n B).carrier ⊆ Set.Icc (fun _ => -R) (fun _ => R) := by
    intro x hx
    have h (j : Fin n) : |x j| ≤ R := by
      have hj := coord hx j
      simp only [Body.eval,start,smul_mulVec,one_mulVec,add_zero,Pi.smul_apply,smul_eq_mul,
        abs_mul,abs_inv,abs_pow,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hj
      rwa [inv_mul_le_iff₀ (by positivity),mul_one] at hj
    exact ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩
  apply (measure_mono bounds).trans_eq
  rw [Real.volume_Icc_pi,upper,pow_mul,ENNReal.ofReal_pow (by positivity)]
  simp [show R - -R = 2^(B+1) by unfold R; ring]

lemma inner_volume (z : V n) (b : ℕ) :
    ENNReal.ofReal ((2^lower n b)⁻¹) ≤ volume (ball z ((2^b)⁻¹)) := by
  let r := ((2:ℝ)^(n+b))⁻¹
  let y : V n := fun j => z j+r
  have bounds : Set.Icc z y ⊆ ball z ((2^b)⁻¹) := by
    intro x hx
    change (x-z) ⬝ᵥ (x-z) ≤ _
    calc
      _ ≤ ∑ _ : Fin n, r*r := by
        apply Finset.sum_le_sum
        intro j _
        have l := sub_nonneg.mpr (hx.1 j)
        have u : x j - z j ≤ r := by have := hx.2 j; unfold y at this; linarith
        exact mul_self_le_mul_self l u
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← pow_two]
        have hn : (n:ℝ) ≤ ((2:ℝ)^n)^2 :=
          (show (n:ℝ) ≤ 2^n by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le).trans
            (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
        refine (mul_le_mul_of_nonneg_right hn (sq_nonneg r)).trans_eq ?_
        unfold r
        rw [← mul_pow,pow_add,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  refine le_trans (le_of_eq ?_) (measure_mono bounds)
  rw [Real.volume_Icc_pi,lower,pow_mul,← inv_pow,ENNReal.ofReal_pow (by positivity)]
  simp [y,r]

lemma ratio_bounds (n : ℕ) : 0 < ratio n ∧ ratio n < 1 := by
  have ht := (step_bounds n).1
  unfold ratio
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ (by linarith)⟩

lemma budget_pos (n B b : ℕ) : 0 < budget n B b := by
  unfold budget
  positivity

lemma dyadic_gap (n B b : ℕ) :
    ENNReal.ofReal (ratio n) ^ budget n B b * ENNReal.ofReal (2^upper n B) <
      ENNReal.ofReal ((2^lower n b)⁻¹) := by
  have hr : 0 ≤ ratio n := by unfold ratio stepSize; positivity
  rw [← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity),budget,pow_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (block n) _) (by positivity))
  rw [inv_pow, inv_mul_lt_iff₀ (by positivity),pow_succ,pow_add]
  field_simp
  linarith

lemma strict_gap (n B b : ℕ) :
    ENNReal.ofReal (ratio n) ^ budget n B b * volume (start n B).carrier <
      ENNReal.ofReal ((2^lower n b)⁻¹) := by
  exact lt_of_le_of_lt (mul_le_mul_right (initial_volume n B) _) (dyadic_gap n B b)

lemma width (k : ℕ) : EncodingSize.rational (2^k) ≤ k+3 ∧
    EncodingSize.rational ((2^k)⁻¹) ≤ k+3 := by
  refine ⟨Grid.Truncate.power_width k,?_⟩
  have hs : ((2:ℤ)^k).sign = 1 := Int.sign_eq_one_of_pos (by positivity)
  simpa [EncodingSize.rational_eq,Rat.num_inv,Rat.den_inv,hs,add_comm,add_left_comm,add_assoc]
    using Grid.Truncate.power_width k

end Exact722
