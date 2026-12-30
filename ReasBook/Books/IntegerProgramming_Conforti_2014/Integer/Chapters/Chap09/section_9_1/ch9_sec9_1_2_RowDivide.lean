/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowQuotient

namespace FlatnessBits.RowDivide
open Binary BitRoutine FieldOps GraphJoin RowDigit RowQuotient RowArithmetic
attribute [local irreducible] body

def digits := ChildRestore.strip.seq (peek.seq BitRoutine.reverse)
def init := (BitRoutine.head true digits).seq
  (combine MatrixCommit.copyBits (combine (constInt 0) (constInt 0))).tail
def divmod := init.seq (RowLoop.machine body)
def quot := divmod.seq peek
def rem := divmod.seq drop

theorem digit_order (a : ℕ) : digits.Emits (integer a) a.bits.reverse := by
  have ht : ChildRestore.strip.Emits (integer a) (natural a) := by
    simp only [integer,Int.natAbs_natCast]
    apply FieldBranch.selected
    simp
    exact MatrixCommit.copy_spec _
  refine chain ht (chain ?_ (rev _))
  rw [FramePair.natural_frame]
  simpa using peeked a.bits []

theorem initial (a d : ℕ) : init.Emits (pair a d) (tape a.bits.reverse d 0 0) :=
  chain (first true _ (digit_order a)) (second _ (concat
    (chain (MatrixCommit.copy_spec _) (DescentPacket.framed _))
    (paired (constant _ _) (constant _ _))))

theorem result (a d : ℕ) (hd : d ≠ 0) :
    divmod.Emits (pair a d) (pair (a/d) (a%d)) :=
  chain (initial a d) (computed a d hd)

theorem quotient (a d : ℕ) (hd : d ≠ 0) :
    quot.Emits (pair a d) (integer (a/d : ℕ)) :=
  chain (result a d hd) (peeked _ _)

theorem remainder (a d : ℕ) (hd : d ≠ 0) :
    rem.Emits (pair a d) (integer (a%d : ℕ)) :=
  chain (result a d hd) (dropped _ _)

end FlatnessBits.RowDivide
