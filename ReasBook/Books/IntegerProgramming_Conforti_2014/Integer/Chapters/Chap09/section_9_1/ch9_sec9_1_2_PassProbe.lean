/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassSweep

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
open Rows (omitHead omit_ok partialM)
variable {q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x
variable (j k : Fin n)
local notation "W" => query (Fin.val k) (Fin.val j) S
local notation "D" => (change B.basisMatrix V)ᵀ

attribute [local irreducible] Rows.get Rows.coefficient Rows.paired
  TrialTransport.plus GaugeProduct.product
def orthTable (q : Polynomial ℕ) := (lift (Rows.paired q)).seq FieldOps.drop
def coordinate (q : Polynomial ℕ) (f : BitRoutine) :=
  Rows.get (omitHead (orthTable q)) (omitHead f) here
def testedVector (q : Polynomial ℕ) := TrialTransport.plus (coordinate q secondIndex)
  (GaugeProduct.product (omitHead (Rows.coefficient q)) (coordinate q here))

theorem table_ok (hq : Rows.Fits q) :
    (orthTable q).Emits W (system (partialM D n) x) :=
  chain (lifted j k (Rows.paired_ok B V x hq)) (dropped _ _)

theorem coordinate_ok (hq : Rows.Fits q) {f : BitRoutine} {r : Fin n}
    (h : f.Emits W (natural r.val)) (i : Fin n) :
    (coordinate q f).Emits (natural i.val ++ W) (rational (orth B V r i)) :=
  Rows.get_ok (i := r) (j := i) (omit_ok _ (table_ok B V x j k hq))
    (omit_ok _ h) (here_ok _ _)

theorem probe_ok (hq : Rows.Fits q) (i : Fin n) :
    (testedVector q).Emits (natural i.val ++ W) (rational (probe B V j k i)) :=
  TrialTransport.added
    (coordinate_ok B V x j k hq (r := j) (IntegerTable.second_ok j k S) i)
    (GaugeProduct.times (omit_ok _ (Rows.coefficient_ok B V x hq j k))
      (coordinate_ok B V x j k hq (r := k) (first_ok j k S) i))

end FlatnessBits.IntegerTable.Passes
