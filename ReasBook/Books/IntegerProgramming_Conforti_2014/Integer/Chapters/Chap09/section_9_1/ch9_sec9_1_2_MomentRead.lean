/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentSandwich
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisPair

/-! Read the weights and transformed rows for the moment sums. The same
system and inverse as in the inner test are used in every contraction. -/
namespace FlatnessBits.MomentCode
open Binary BitRoutine FieldOps FieldOffset Columns QueueCount AxisProduct
open GraphJoin (concat)
open scoped Matrix
attribute [local irreducible] AxisProduct.entry AxisProduct.slack FieldOffset.offset
  InputAxis.height
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (M D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ)

def tape := frame (system (0 : Matrix (Fin m) (Fin 0) ℚ) w) ++ AxisInner.input A b M D a
def extract := drop.seq drop.tail
def count := extract.seq rowCount
def width := extract.seq dim
def weight := peek.tail.seq offset
def gap := extract.tail.seq slack
def move := RowDigit.combine (drop.seq peek) drop.tail
def normal := move.seq (extract.tail.tail.seq entry)

theorem source : extract.Emits (tape A b M D a w) (packet A b D a) :=
  chain (dropped _ _) (second _ (dropped _ _))

theorem count_ok : count.Emits (tape A b M D a w) (marks m) :=
  chain (source A b M D a w) (rows A b D a)

theorem width_ok : width.Emits (tape A b M D a w) (marks n) :=
  chain (source A b M D a w) (chain (dropped _ _) (InputAxis.rows D a))

theorem weight_ok (i : Fin m) :
    weight.Emits (natural i.val ++ tape A b M D a w) (rational (w i)) :=
  chain (carry _ (peeked _ _)) (SystemOffsets.rhs (0 : Matrix (Fin m) (Fin 0) ℚ) w i)

theorem gap_ok (i : Fin m) :
    gap.Emits (natural i.val ++ tape A b M D a w) (rational ((b - A *ᵥ a) i)) :=
  chain (carry _ (source A b M D a w)) (margin A b D a i)

theorem moved (i j : ℕ) (s : Bits) :
    move.Emits (query i j s) (query j i s) := by
  have h : (drop.seq peek).Emits (query i j s) j.bits := by
    refine chain (skip _ _) ?_
    rw [FramePair.natural_frame]
    exact peeked _ _
  have g := chain h (DescentPacket.framed _)
  rw [← FramePair.natural_frame] at g
  exact concat g (carry _ (skip _ _))

theorem normal_ok (i : Fin m) (j : Fin n) :
    normal.Emits (query i.val j.val (tape A b M D a w)) (rational ((A * D) i j)) :=
  chain (moved _ _ _) (chain (carry _ (carry _ (source A b M D a w))) (product A b D a i j))

end FlatnessBits.MomentCode
