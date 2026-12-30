/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Generation
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Power

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

/-- All payloads for the generator. This power bound sums one charge
per window. The product estimate of charge_uniform is per window only. -/
theorem packet_power (m L : ℕ) (hl : 1 ≤ L) :
    (generationPoly m).eval L ≤ (L+1)^((m+5)*(m+1)+(12+m*3+1)) := by
  rw [eval_generation,pow_add _ ((m+5)*(m+1))]
  refine Nat.mul_le_mul (Assembly.tags_power m L hl) ?_
  have h := Nat.succ_le_succ hl
  have h₁ : 4096 ≤ (L+1)^12 := (show 4096 = 2^12 by decide).le.trans
    (Nat.pow_le_pow_left h _)
  have h₂ := Nat.pow_le_pow_left (Assembly.lift_two m (L+1) h) 3
  rw [pow_succ,pow_add,pow_mul]
  exact Nat.mul_le_mul_right (L+1) (Nat.mul_le_mul h₁ h₂)

theorem allSteps_power {m : ℕ} (p : CuttingStockProblem m) :
    allSteps p ≤ (p.fieldBits+1)^((m+5)*(m+1)+(12+m*3+1)) :=
  (allSteps_le p).trans (packet_power m p.fieldBits (Nat.succ_pos _))

end CuttingStockProblem.Cells820.BoxPacket
