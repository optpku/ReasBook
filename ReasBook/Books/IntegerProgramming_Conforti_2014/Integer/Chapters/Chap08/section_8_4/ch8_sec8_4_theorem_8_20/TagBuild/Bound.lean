/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.TagBuild.Cost

namespace CuttingStockProblem.Cells820.TagBuild
open BitRun

/-- A uniform bound compatible with the existing list-assembly accounting.
The exponent on the field length in this bound still depends on m. -/
def overhead (m L : ℕ) := 2048 * (m+2)^2 * (L+1) * 2^(m+1)

lemma local_cost (m L : ℕ) :
    readCost m L + activeCost m L + (m+1)*(4*count m L+2) + 6 ≤
      1024 * (m+2)^2 * (L+1) * count m L := by
  unfold readCost activeCost tagsCost rangeCost count itemCost fee width
  ring_nf
  omega

theorem cost_bound (m L : ℕ) :
    cost m L ≤ Windows.limit m L * overhead m L := by
  let N := count m L
  let B := 1024 * (m+2)^2 * (L+1)
  let t := Windows.limit m L
  have hn : 1 ≤ N := by change 0 < N; unfold N count; positivity
  have ht : N ≤ t := Nat.le_self_pow (by omega : m+1 ≠ 0) N
  have hu : (N+1)^(m+1) ≤ 2^(m+1)*t := by
    rw [show t = N^(m+1) from rfl,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hw : t ≤ 2^(m+1)*t := Nat.le_mul_of_pos_left _ (by positivity)
  have hb : (m+1)*6+8 ≤ B := by unfold B; ring_nf; omega
  have h₁ := (local_cost m L).trans (Nat.mul_le_mul_left B (ht.trans hw))
  have h₂ : (m+1)*(6*(N+1)^(m+1)) + 8*t ≤ B * (2^(m+1)*t) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hb)
    rw [Nat.add_mul ((m+1)*6) 8,Nat.mul_assoc (m+1) 6]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
      (Nat.mul_le_mul_left _ hw)
  calc
    cost m L = (readCost m L + activeCost m L + (m+1)*(4*count m L+2) + 6) +
        ((m+1)*(6*(N+1)^(m+1)) + 8*t) := by unfold cost windowCost N t; ring
    _ ≤ _ := (Nat.add_le_add h₁ h₂).trans_eq (by unfold overhead B t; ring)

lemma overhead_bound (m L : ℕ) (hl : 1 ≤ L) : overhead m L ≤ Assembly.factor m L := by
  have hb : 2 ≤ L+1 := Nat.succ_le_succ hl
  have hm : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self
  calc
    _ ≤ 2^11 * (2^(m+1))^2 * (L+1) * 2^(m+1) := by
      unfold overhead
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)))
    _ ≤ (L+1)^11 * ((L+1)^(m+1))^2 * (L+1) * (L+1)^(m+1) := by gcongr
    _ = (L+1)^(11+(m+1)*2+1+(m+1)) := by rw [pow_add _ (11+(m+1)*2+1),pow_succ _ (11+(m+1)*2),pow_add _ 11,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega : 11+(m+1)*2+1+(m+1) ≤ 22+7*m)

variable {m : ℕ} (p : CuttingStockProblem m)

theorem run_bound :
    (run (input p)).steps ≤ Windows.limit m p.fieldBits * overhead m p.fieldBits :=
  (run_le p).trans (cost_bound _ _)

theorem run_factor :
    (run (input p)).steps ≤ countBound m p.fieldBits * Assembly.factor m p.fieldBits :=
  (run_bound p).trans (Nat.mul_le_mul
    ((Nat.le_succ _).trans (Assembly.label_count _ _)) (overhead_bound _ _ (Nat.succ_pos _)))

end CuttingStockProblem.Cells820.TagBuild
