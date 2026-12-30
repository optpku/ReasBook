/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Build

namespace CuttingStockProblem.Cells820.Assembly

/-- Explicit, uniform exponents for the number of calls. -/
def degree (m : ℕ) :=
  (m+3) + (((m+5)*(m+1)+1)*((m+2)*2^m) + (m+1))

lemma lift_two (m b : ℕ) (hb : 2 ≤ b) : m+1 ≤ b^m :=
  (show m+1 ≤ 2^m from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hb _)

lemma tags_power (m L : ℕ) (hl : 1 ≤ L) :
    Windows.limit m L ≤ (L+1)^((m+5)*(m+1)) := by
  let b := L+1
  have hb : 2 ≤ b := Nat.succ_le_succ hl
  have hm : 2*(m+2) ≤ b^(m+2) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hb (lift_two (m+1) b hb)
  rw [Windows.limit,pow_mul]
  apply Nat.pow_le_pow_left
  change b * _ * (b*b) ≤ b^(m+5)
  calc
    _ ≤ b*b^(m+2)*(b*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = _ := by rw [show m+5=m+2+3 by omega,pow_add]; ring

lemma count_power (m L : ℕ) (hl : 1 ≤ L) :
    countBound m L ≤ (L+1)^degree m := by
  let b := L+1
  have hb : 2 ≤ b := Nat.succ_le_succ hl
  have hw : Windows.limit m L + 1 ≤ b^((m+5)*(m+1)+1) := by
    have ht : Windows.limit m L ≤ b^((m+5)*(m+1)) := tags_power m L hl
    have hp : 1 ≤ b^((m+5)*(m+1)) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    exact (show _ ≤ b^((m+5)*(m+1))*2 by omega).trans (Nat.mul_le_mul_left _ hb)
  have h₂ : 2^m+1 ≤ b^(m+1) := by
    rw [pow_succ]
    have h := Nat.pow_le_pow_left hb m
    have := Nat.two_pow_pos m
    exact (show _ ≤ b^m*2 by omega).trans (Nat.mul_le_mul_left _ hb)
  have h₁ : m+L+3 ≤ b^(m+3) := by
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right b (lift_two (m+2) b hb))
    unfold b
    nlinarith
  rw [degree,pow_add,pow_add _ (_ * _),pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.mul_le_mul (Nat.pow_le_pow_left hw _) h₂)

lemma degree_bound (m : ℕ) : degree m + (22+7*m) + 3 ≤ 2^(4*m+6) := by
  let a := 2^m
  have hm : m+1 ≤ a := Nat.lt_two_pow_self
  have hp : 1 ≤ a := by omega
  have h₂ : a ≤ a^2 := Nat.le_self_pow (by decide) _
  have h₄ : a ≤ a^4 := Nat.le_self_pow (by decide) _
  have hk : (m+2)*2^m ≤ 2*a^2 := by
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hj : (m+5)*(m+1)+1 ≤ 6*a^2 := by
    have he := Nat.mul_le_mul (show m+5 ≤ 5*a by omega) hm
    nlinarith
  have hh : ((m+5)*(m+1)+1)*((m+2)*2^m) ≤ 12*a^4 :=
    (Nat.mul_le_mul hj hk).trans_eq (by ring)
  rw [pow_add,Nat.mul_comm 4 m,pow_mul]
  change degree m + _ + 3 ≤ a^4 * 64
  unfold degree
  omega

end CuttingStockProblem.Cells820.Assembly
