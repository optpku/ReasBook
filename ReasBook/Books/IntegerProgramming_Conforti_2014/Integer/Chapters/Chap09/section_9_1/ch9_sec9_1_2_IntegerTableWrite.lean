/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableResidual

namespace FlatnessBits.IntegerTable.Rows
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open Conforti96.RationalOrthogonal
open AxisProduct (skip)
open VertexTuples (blocks)
open MatrixCommit (copyBits copy_spec)
open GraphJoin (concat together)
open DescentPacket (framed wrap)
open WordUnimodularInverse (cast)
open Forward.Elim (square square_ok convertShape convert_ok)
attribute [local irreducible] AxisVisit.table AxisPair.fetch AxisState.center
  FieldOffset.cell GaugeCheck.cast Forward.Elim.square Forward.Elim.convertShape
variable {n : ℕ}

variable (D : Shape n) (x : Fin n → ℚ) (r : Fin n)
local notation "T" => partialM D (Fin.val r)
local notation "W" => natural (Fin.val r) ++ AxisProduct.packet D x T x

attribute [local irreducible] component get SharpChoice.choose eqCode
def srcM := FieldOps.drop.seq peek
def dstM := FieldOps.drop.seq FieldOps.drop
def cellCode := SharpChoice.choose (eqCode secondIndex (lift here))
  (component (lift srcM) secondIndex (lift dstM) here) (get (lift dstM) secondIndex here)
def writeRow := square Forward.size cellCode Forward.rhs

theorem cellCode_ok (i j : Fin n) :
    cellCode.Emits (query j.val i.val W) (rational (partialM D (r.val + 1) i j)) := by
  have hs : srcM.Emits W (system D x) := chain (skip _ _) (peeked _ _)
  have ht : dstM.Emits W (system T x) := chain (skip _ _) (dropped _ _)
  have hc := equal (i := i) (j := r) (second_ok i j W) (lifted i j (here_ok r.val _))
  have h := SharpChoice.taken hc
    (component_ok (i := i) (j := j) (lifted i j hs) (second_ok i j W)
      (lifted i j ht) (first_ok i j W))
    (get_ok (i := i) (j := j) (lifted i j ht) (second_ok i j W) (first_ok i j W))
  rw [next_entry]
  by_cases hi : i = r
  · subst i
    simpa [cellCode, entry] using h
  · simpa [cellCode, hi] using h

theorem writeRow_ok :
    writeRow.Emits W (system (partialM D (r.val + 1)) x) :=
  square_ok (Forward.size_ok D x T r) _ _ (cellCode_ok D x r) (Forward.rhs_ok D x T r)

end FlatnessBits.IntegerTable.Rows
