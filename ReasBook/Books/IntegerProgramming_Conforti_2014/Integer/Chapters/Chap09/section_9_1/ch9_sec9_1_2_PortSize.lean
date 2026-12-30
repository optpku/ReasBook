/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortBatch

namespace FlatnessBits.PortSize
open BitRoutine FieldBranch PortBatch

theorem seqLen (a b : BitRoutine) :
    (a.seq b).code.length = ProgramChain.base a.code.length + b.code.length := by
  simp only [seq, ProgramChain.chain, List.length_append, ProgramChain.size, List.length_map]

theorem branchLen (a b : BitRoutine) :
    (branch a b).code.length = a.code.length + 1 + b.code.length := by
  simp only [branch, choose,List.length_append,List.length_cons,List.length_map]

theorem tailLen (a : BitRoutine) :
    a.tail.code.length = FrameTail.header.length + a.code.length := by
  simp only [tail, FrameTail.code, List.length_append, List.length_map]

def stride :=
  ProgramChain.base PortBatch.guard.code.length +
  (GraphJoin.erase.code.length + 1) +
  ProgramChain.base duplicate.code.length +
  ProgramChain.base rest.tail.code.length +
  ProgramChain.base (head true PortBatch.body).code.length +
  FrameTail.header.length

theorem increment (i : ℕ) :
    (loop (i+1)).code.length = stride + (loop i).code.length := by
  rw [loop,seqLen,branchLen,PortBatch.step,seqLen,seqLen,seqLen,tailLen (loop i)]
  simp only [stride,Nat.add_assoc]

/-- The continuation is relocated once per slot. The fixed code length
grows linearly in the allowed number of children. -/
theorem linear (i : ℕ) :
    (loop i).code.length = i*stride + (loop 0).code.length := by
  induction i with
  | zero => rw [Nat.zero_mul, Nat.zero_add]
  | succ i ih =>
    rw [increment, ih, Nat.succ_mul, Nat.add_comm (i*stride) stride, Nat.add_assoc]

end FlatnessBits.PortSize
