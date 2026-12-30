/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassSizeCheck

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


open FieldOffset (query)
open BasisConditions (adjacentOK accepted sizeOK)
attribute [local irreducible] weight coordinate testedVector TrialBits.le
  AxisFold.every init checkSize InputAxis.height

def wholeCompare (q : Polynomial ℕ) :=
  TrialBits.le (weight q 1 (coordinate q here)) (weight q 1 (testedVector q))
def adjacentIndex := together here
  (together ((FieldBranch.tag true InputAxis.height).seq InputAxis.binary) FieldOps.drop)
def checkAdjacent (q : Polynomial ℕ) :=
  AxisFold.every (init.seq peek) (adjacentIndex.seq (wholeCompare q))

variable {q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

theorem index_ok (i : Fin (n - 1)) :
    adjacentIndex.Emits (natural i.val ++ S) (query i.val (i.val + 1) S) := by
  have h : i.val ≤ (S).length := by rw [SharpState.size]; omega
  have hm : (FieldBranch.tag true InputAxis.height).Emits (natural i.val ++ S)
      (marks (i.val + 1)) := by
    rw [QueueCount.succ]
    exact tagged true (InputAxis.read_count _ _ h)
  exact concat (here_ok _ _) (concat (chain hm (InputAxis.encoded _)) (AxisProduct.skip _ _))

theorem whole_ok (hq : Rows.Fits q) (i : Fin (n - 1)) :
    (wholeCompare q).Emits (query i.val (i.val + 1) S)
      [decide (BasisConditions.before B V i ≤ BasisConditions.after B V i)] := by
  let u := right n i
  let v := left n i
  have hx := weight_ok B V x u v hq 1 (v := probe B V u v) (probe_ok B V x u v hq)
  have hy := weight_ok B V x u v hq 1 (v := orth B V v)
    (coordinate_ok B V x u v hq (r := v) (first_ok u v S))
  simpa only [wholeCompare, BasisConditions.before, BasisConditions.after, one_mul] using
    TrialBits.compare hy hx

theorem adjacent_check (hq : Rows.Fits q) :
    (checkAdjacent q).Emits S [adjacentOK B V] :=
  all_bits (chain (init_ok B V x) (peeked _ _))
    (fun i => decide (BasisConditions.before B V i ≤ BasisConditions.after B V i))
    (fun i => chain (index_ok B V x i) (whole_ok B V x hq i))

def verifyState (q : Polynomial ℕ) := RowBounded.both (checkSize q) (checkAdjacent q)

theorem state_check (hq : Rows.Fits q) :
    (verifyState q).Emits S [accepted B V] :=
  RowBounded.and_bits (checkSize_ok B V x hq) (adjacent_check B V x hq)

end FlatnessBits.IntegerTable.Passes
