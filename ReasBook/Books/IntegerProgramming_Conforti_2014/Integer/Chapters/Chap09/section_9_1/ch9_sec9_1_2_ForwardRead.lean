/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardPivot

namespace FlatnessBits.Forward.Elim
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

open GaugeProduct (times minus)
open RowDigit (combine)
attribute [local irreducible] old GaugeProduct.product AxisInverse.expected

def swap := combine (FieldOps.drop.seq peek) FieldOps.drop.tail
def duplicate := combine peek copyBits
def delta := GaugeProduct.difference AxisProduct.entry AxisInverse.expected
def scale := UpdateCode.totalDiv (FieldOps.drop.tail.seq delta)
  (FieldOps.drop.seq (FieldOps.drop.seq (duplicate.seq AxisProduct.entry)))
def update := GaugeProduct.difference (FieldOps.drop.tail.tail.seq old)
  (GaugeProduct.product (FieldOps.drop.seq (swap.seq old)) scale)

theorem swap_ok (i j : ℕ) (s : Bits) :
    swap.Emits (query j i s) (query i j s) := by
  have h : peek.Emits (natural i ++ s) i.bits := by
    rw [FramePair.natural_frame]
    exact peeked _ _
  have he := chain (chain (skip j _) h) (framed _)
  rw [← FramePair.natural_frame] at he
  exact concat he (carry _ (skip _ _))

theorem dup_ok (i : ℕ) (s : Bits) :
    duplicate.Emits (natural i ++ s) (query i i s) := by
  have he := chain (peeked i.bits s) (framed _)
  rw [← FramePair.natural_frame] at he
  exact concat he (copy_spec _)

theorem scale_ok (i j : Fin n) :
    scale.Emits (query j.val i.val W)
      (rational (((D * X) r j - (1 : Shape n) r j) / (D * X) r r)) :=
  UpdateCode.quotient (chain (carry _ (skip _ _))
    (minus (AxisProduct.product D x X x r j) (AxisInverse.expected_ok Q r j)))
    (chain (skip _ _) (chain (skip _ _)
      (chain (dup_ok _ _) (AxisProduct.product D x X x r r))))

attribute [local irreducible] scale
theorem update_ok (i j : Fin n) :
    update.Emits (query j.val i.val W) (rational (pivot D X r i j)) :=
  minus (chain (carry _ (carry _ (skip _ _))) (old_ok D x X i j))
    (times (chain (skip _ _) (chain (swap_ok _ _ _) (old_ok D x X i r))) (scale_ok D x X r i j))

end FlatnessBits.Forward.Elim
