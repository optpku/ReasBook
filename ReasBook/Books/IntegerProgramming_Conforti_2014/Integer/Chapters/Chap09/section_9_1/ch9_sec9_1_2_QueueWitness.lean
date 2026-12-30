/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TapeReplay
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedVectorWriter

/-! Exercise 9.10. A negative answer writes the one-bit tag. A
positive answer emits every signed entry returned by back substitution. -/
namespace FlatnessBits.QueueWitness
open Polynomial TapeEnd
variable {n : ℕ}

def emit : Answer n → Bits × ℕ
  | none => RoutineRun.attach [true] []
  | some z => SignedVectorWriter.tagged false z

theorem length (a : Answer n) : (TapeReplay.encode a).length = 2*output a+1 := by
  cases a <;> simp [TapeReplay.encode,output,RestoreSize.vector_bits]

theorem written (a : Answer n) :
    ∃ t, emit a = (TapeReplay.encode a,t) ∧ (TapeReplay.encode a).length < t ∧
      t ≤ SignedVectorWriter.budget.eval (TapeReplay.encode a).length := by
  cases a with
  | none =>
    refine ⟨3,by simp [emit,RoutineRun.attached,TapeReplay.encode],by simp [TapeReplay.encode],?_⟩
    rw [SignedVectorWriter.budget,eval_add,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
    omega
  | some z => exact SignedVectorWriter.spec false z

end FlatnessBits.QueueWitness
