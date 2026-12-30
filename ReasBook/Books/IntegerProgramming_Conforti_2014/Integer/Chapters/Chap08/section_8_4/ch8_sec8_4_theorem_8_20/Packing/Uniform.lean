/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.ReadCost

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

lemma total_le (m L : ℕ) :
    total m L ≤ 1000*(side m+1)^3*(m+L+2) := by
  have hr : readCost m L (side m) (m+L+1) (m+L+1) (6*side m+1) ≤
      readCost (side m) L (side m) (m+L+1) (m+L+1) (6*side m+1) := by
    have := items m
    unfold readCost vectorCost recordLength
    gcongr
  unfold total
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right hr _) _) ?_
  unfold bound buildCost bodyCost columnCost blockCost lineCost indexCost serializeCost
    bitsBound readCost vectorCost recordLength
  generalize side m = s
  have hs : s.size ≤ s := Nat.size_le.mpr Nat.lt_two_pow_self
  ring_nf
  omega

lemma side_le (m : ℕ) : side m + 1 ≤ 8*(2^m)^2 := by
  have ht : m+1 ≤ 2^m := Nat.lt_two_pow_self
  unfold side maxDim
  nlinarith [Nat.mul_le_mul_right (2^m) ht,Nat.le_mul_self (2^m)]

variable {m : ℕ} (p : CuttingStockProblem m)

lemma factor_le : m+p.fieldBits+2 ≤ 4*2^m*cutting_stock_log_factor p.largestEntry := by
  have ht : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have ha : 1 ≤ cutting_stock_log_factor p.largestEntry := Nat.succ_pos _
  have hb : p.fieldBits ≤ cutting_stock_log_factor p.largestEntry := by
    unfold fieldBits cutting_stock_log_factor
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _))
  nlinarith [Nat.mul_le_mul_left (2^m) ha,
    Nat.mul_le_mul_right (cutting_stock_log_factor p.largestEntry) ht]

lemma total_uniform : total m p.fieldBits ≤ Fast820.limit p 2048000 7 := by
  refine (total_le m p.fieldBits).trans ?_
  calc
    _ ≤ 1000*(8*(2^m)^2)^3*(4*2^m*cutting_stock_log_factor p.largestEntry) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (side_le m) _)) (factor_le p)
    _ = Fast820.limit p 2048000 7 := by
      unfold Fast820.limit
      rw [Nat.mul_comm 7 m,pow_mul]
      ring

/-- One job only. These constants bound reading the packet, building
and encoding the ILP, and relaying it. They exclude the ILP solver. -/
theorem uniform (q : Job p) (B : ℕ) (hd : dim p q ≤ maxDim m) (he : q.2 ≤ 2^m)
    (hb : B ≤ goal p) :
    (deliver (packet p q B)).out = payload p q B ∧
    (deliver (packet p q B)).steps ≤ Fast820.limit p 2048000 7 :=
  ⟨deliver_eq p q B,(deliver_steps p q B hd he hb).trans (total_uniform p)⟩

theorem send_uniform (q : Job p) (B : ℕ) (hd : dim p q ≤ maxDim m) (he : q.2 ≤ 2^m)
    (hb : B ≤ goal p) :
    (send (source p q B)).out = payload p q B ∧
    (send (source p q B)).steps ≤ Fast820.limit p 2048000 7 := by
  have ht := (uniform p q B hd he hb).2
  rw [deliver,bind_steps,read_eq] at ht
  exact ⟨send_eq p q B,by omega⟩

end CuttingStockProblem.Cells820.Packing
