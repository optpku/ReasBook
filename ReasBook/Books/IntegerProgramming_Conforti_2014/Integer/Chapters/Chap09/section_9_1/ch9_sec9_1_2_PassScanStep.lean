/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassCompare

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}

open PrintedRun (interchange)
open PrintedTransition (nextWord)
open FieldOffset (query)
variable {q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

attribute [local irreducible] comparePair swapColumns SharpChoice.choose start

def init := start.seq (Driver.guard.seq (branch copyBits (combine Driver.dec FieldOps.drop)))
def adjacent := together (second.seq InputAxis.binary)
  (together ((FieldBranch.tag true second).seq InputAxis.binary) doubleDrop)
def exchange := adjacent.seq (swapColumns rest here secondIndex)
def advance := combine Driver.dec (combine (FieldBranch.tag true second) doubleDrop)
def checkPair (q : Polynomial ℕ) :=
  SharpChoice.choose (adjacent.seq (comparePair q))
    (FieldBranch.tag false (FieldBranch.tag true exchange)) (FieldBranch.tag true advance)
def scanStep (q : Polynomial ℕ) :=
  Driver.guard.seq (branch (FieldBranch.tag false (FieldBranch.tag false doubleDrop)) (checkPair q))

theorem init_ok : init.Emits S (tape (n - 1) 0 S) := by
  refine chain (start_ok B V x) (chain (guard n 0 S) ?_)
  cases n with
  | zero => exact selected _ _ false (copy_spec _)
  | succ n =>
    rw [show (!(marks (n + 1)).isEmpty) = true by simp [marks]]
    exact selected _ _ true (concat (chain (dec_ok n _) (framed _)) (dropped _ _))

theorem adjacent_ok (r k : ℕ) (s : Bits) :
    adjacent.Emits (tape r k s) (query k (k + 1) s) :=
  concat (chain (second_ok _ _ _) (InputAxis.encoded _))
    (concat (chain (next_index _ _ _) (InputAxis.encoded _)) (strip _ _ _))

theorem exchange_ok (r : ℕ) (i : Fin (n - 1)) :
    exchange.Emits (tape r i.val S) (state (interchange V i) B.basisMatrix x) :=
  by
    let j := right n i
    let k := left n i
    have h := swap_ok (V := V) (M := B.basisMatrix) (a := x) (u := k) (v := j)
      (rest_ok j k S) (first_ok j k S) (IntegerTable.second_ok j k S)
    exact chain (adjacent_ok r i.val S) h

theorem advance_ok (r k : ℕ) (s : Bits) :
    advance.Emits (tape (r + 1) k s) (tape r (k + 1) s) :=
  concat (chain (dec_ok r _) (framed _))
    (concat (chain (next_index _ _ _) (framed _)) (strip _ _ _))

theorem end_ok (q : Polynomial ℕ) (k : ℕ) :
    (scanStep q).Emits (tape 0 k S) (false :: nextWord B x V none) :=
  chain (guard 0 k S) (selected _ _ false (tagged false (tagged false (strip _ _ _))))

theorem visit_ok (hq : Rows.Fits q) (r : ℕ) (i : Fin (n - 1)) :
    (scanStep q).Emits (tape (r + 1) i.val S)
      (if bad B V i then false :: nextWord B x V (some i)
       else true :: tape r (i.val + 1) S) := by
  have ht := guard (r + 1) i.val S
  rw [show (!(marks (r + 1)).isEmpty) = true by simp [marks]] at ht
  exact chain ht (selected _ _ true
    (SharpChoice.taken (chain (adjacent_ok _ _ _) (bad_ok B V x hq i))
      (tagged false (tagged true (exchange_ok B V x _ i))) (tagged true (advance_ok _ _ _))))

end FlatnessBits.IntegerTable.Passes
