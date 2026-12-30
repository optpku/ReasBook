/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Visits

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

open Polynomial

noncomputable def visitPoly (m : ℕ) : Polynomial ℕ := C (4096*(m+1)^3) * (X+C 1)
noncomputable def generationPoly (m : ℕ) := labelsPoly m * visitPoly m

lemma eval_visit (m L : ℕ) : (visitPoly m).eval L = single m L := by
  simp only [visitPoly,single,eval_mul,eval_C,eval_add,eval_X]

lemma eval_generation (m L : ℕ) :
    (generationPoly m).eval L = Windows.limit m L * single m L := by
  rw [generationPoly,eval_mul,eval_labels,eval_visit]

variable {m : ℕ} (p : CuttingStockProblem m)

def allSteps := accumulated p (windows p)

/-- If a client has already counted one unit per sent bit, add this
quantity only. Each actual relay takes two transitions per bit and
two final transitions. The remaining unit resumes the bind. -/
def supplement (b : Bill) :=
  ((windows p).map (preparation p)).sum + b.sent + 3*b.calls

theorem allSteps_le : allSteps p ≤ (generationPoly m).eval p.fieldBits := by
  rw [eval_generation]
  exact (accumulated_le p _).trans (Nat.mul_le_mul_right _ (windows_bound p))

theorem generate_charge (e : Kernel) {L : p.Plan} {b : Bill}
    (h : Windows.generate p e = some (L,b)) :
    b.calls = (windows p).length ∧
    b.sent + supplement p b = allSteps p ∧
    allSteps p ≤ b.calls * single m p.fieldBits ∧
    allSteps p ≤ (generationPoly m).eval p.fieldBits := by
  obtain ⟨hc,he⟩ := collect_charge p e (windows p) h
  refine ⟨hc,?_,?_,allSteps_le p⟩
  · unfold allSteps supplement
    omega
  · rw [hc]
    exact accumulated_le p _

theorem supplement_le (e : Kernel) {L : p.Plan} {b : Bill}
    (h : Windows.generate p e = some (L,b)) :
    supplement p b ≤ (generationPoly m).eval p.fieldBits := by
  obtain ⟨_,he,_,hb⟩ := generate_charge p e h
  omega

end CuttingStockProblem.Cells820.BoxPacket
