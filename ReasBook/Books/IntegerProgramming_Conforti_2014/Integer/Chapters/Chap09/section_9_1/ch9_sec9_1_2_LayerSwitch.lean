/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerGateCode

namespace FlatnessBits.LayerSwitch
open BranchTape LayerCells Binary FieldBranch
variable {k : ℕ} {tail bs : Bits} {vs : Queue k} {a : BitRoutine}

/-- The input is a framed tagged word followed by the saved suffix.
The false branch returns just the framed payload. -/
def select (b : BitRoutine) := branch GraphJoin.erase (branch FieldOps.peek b)

theorem left (b : BitRoutine) (bs tail : Bits) :
    (select b).Emits (frame (false :: bs) ++ tail) bs :=
  selected _ _ true (selected _ _ false (FieldOps.peeked _ _))

theorem right {x y : Bits} (he : a.Emits (frame x ++ tail) y) :
    (select a).Emits (frame (true :: x) ++ tail) y :=
  selected _ _ true (selected _ _ true he)

def resume (a : BitRoutine) := select (QueuePrepend.routine.seq a)

theorem resumed {x : Bits} (he : a.Emits (x ++ tail) bs) :
    (resume a).Emits (frame (true :: x) ++ tail) bs :=
  right (BitRoutine.chain (a := QueuePrepend.routine) ⟨_, QueuePrepend.execution x tail⟩ he)

def dispatch (k : ℕ) (a : BitRoutine) :=
  select ((BitRoutine.head true (LayerProbe.machine k)).seq (resume a))

theorem point (k : ℕ) (a : BitRoutine) (bs tail : Bits) :
    (dispatch k a).Emits (frame (false :: bs) ++ tail) bs := left _ _ _

theorem leaf (a : BitRoutine) (tail : Bits)
    (h : (LayerProbe.machine k).Emits (pack vs) (false :: bs)) :
    (dispatch k a).Emits (frame (true :: pack vs) ++ tail) bs :=
  right (BitRoutine.chain (BitRoutine.first true tail h) (left _ _ _))

theorem next (h : (LayerProbe.machine k).Emits (pack vs) (true :: pack vs))
    (he : a.Emits (pack vs ++ tail) bs) :
    (dispatch k a).Emits (frame (true :: pack vs) ++ tail) bs :=
  right (BitRoutine.chain (BitRoutine.first true tail h) (resumed he))

def beginQueue (k : ℕ) (a : BitRoutine) :=
  (LayerProbe.machine k).seq (branch MatrixCommit.copyBits a)

theorem solved (a : BitRoutine) (h : (LayerProbe.machine k).Emits (pack vs) (false :: bs)) :
    (beginQueue k a).Emits (pack vs) bs :=
  BitRoutine.chain h (selected _ _ false (MatrixCommit.copy_spec bs))

theorem queued (h : (LayerProbe.machine k).Emits (pack vs) (true :: pack vs))
    (he : a.Emits (pack vs) bs) : (beginQueue k a).Emits (pack vs) bs :=
  BitRoutine.chain h (selected _ _ true he)

end FlatnessBits.LayerSwitch
