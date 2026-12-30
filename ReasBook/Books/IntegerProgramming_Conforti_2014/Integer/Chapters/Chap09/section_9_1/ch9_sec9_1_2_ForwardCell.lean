/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardLimit

namespace FlatnessBits.Forward
open scoped Matrix
open FlatnessSupport BallGain Columns
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose AxisVisit.each AxisProduct.entry
  FieldOffset.cell FieldOffset.offset AxisInverse.sameIndex GaugeProduct.difference
  UpdateCode.totalDiv
variable {n : ℕ}

variable (D : Shape n) (x : Fin n → ℚ) (X : Shape n) (r : Fin n)
local notation "Q" => packet D x X x
local notation "W" => natural (Fin.val r) ++ Q

def updated := UpdateCode.totalDiv (GaugeProduct.difference AxisInverse.expected AxisProduct.entry)
  (FieldOps.drop.seq (peek.tail.seq BallObjective.diagCode))
def old := FieldOps.drop.tail.tail.seq cell
def pick := SharpChoice.choose (FieldOps.drop.seq AxisInverse.sameIndex)
  (FieldOps.drop.tail.tail.seq updated) (FieldOps.drop.tail.tail.seq old)

theorem updated_ok (i j : Fin n) :
    updated.Emits (query j.val i.val Q)
      (rational (((1 : Shape n) i j - (D * X) i j) / D i i)) :=
  UpdateCode.quotient (GaugeProduct.minus (AxisInverse.expected_ok Q i j)
    (AxisProduct.product D x X x i j))
    (chain (skip _ _) (chain (carry _ (peeked _ _)) (BallObjective.diagonal D x i)))

theorem old_ok (i j : Fin n) :
    old.Emits (query j.val i.val Q) (rational (X i j)) :=
  chain (carry _ (carry _ (dropped _ _))) (SystemOffsets.matrix X x i j)

attribute [local irreducible] old updated
theorem pick_ok (i j : Fin n) :
    pick.Emits (query j.val i.val W) (rational (advance D X r i j)) := by
  have h := SharpChoice.taken (chain (skip j.val _) (AxisInverse.compare Q r i))
    (chain (carry j.val (carry i.val (skip r.val _))) (updated_ok D x X i j))
    (chain (carry j.val (carry i.val (skip r.val _))) (old_ok D x X i j))
  by_cases he : r = i <;> simpa [pick,advance,he,query] using h

end FlatnessBits.Forward
