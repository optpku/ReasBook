/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableLoop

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


open Polynomial Conforti96
open AxisProduct (packet)
open RowDigit (combine)
open Forward.Elim (multiply multiply_ok trans trans_ok)
attribute [local irreducible] asSystem Forward.Elim.multiply Forward.Elim.trans build ratioCode subtractRounded

def vectors := ((combine FieldOps.drop asSystem).seq Forward.Elim.multiply).seq Forward.Elim.trans
def paired (q : Polynomial ℕ) := vectors.seq (combine copyBits (build q))
def coefficient (q : Polynomial ℕ) :=
  ratioCode ((lift (paired q)).seq peek) secondIndex ((lift (paired q)).seq FieldOps.drop) here

variable {q : Polynomial ℕ} (B : RationalBasis n) (V : ZMatrix n) (a : Fin n → ℚ)
local notation "S" => state V B.basisMatrix a
local notation "D" => (change B.basisMatrix V)ᵀ

theorem vectors_ok : vectors.Emits S (system D a) :=
  chain (chain (concat (chain (dropped _ _) (framed _)) (system_ok V B.basisMatrix a))
    (multiply_ok B.basisMatrix a (cast V))) (trans_ok _ _)

theorem paired_ok (hq : Fits q) :
    (paired q).Emits S (packet D a (partialM D n) a) :=
  chain (vectors_ok B V a) (concat (chain (copy_spec _) (framed _)) (build_ok hq D a))

attribute [local irreducible] paired
theorem coefficient_ok (hq : Fits q) (j k : Fin n) :
    (coefficient q).Emits (query k.val j.val S) (rational (coeff B V j k)) := by
  have h := lifted j k (paired_ok B V a hq)
  exact ratio_ok (M := D) (T := partialM D n) (a := a) (b := a) (i := j) (j := k)
    (chain h (peeked _ _)) (second_ok j k S) (chain h (dropped _ _)) (first_ok j k S)

def applyShear (q : Polynomial ℕ) := subtractRounded rest secondIndex here (coefficient q)

theorem shear_ok (hq : Fits q) (j k : Fin n) :
    (applyShear q).Emits (query k.val j.val S)
      (state (RationalSweep.shear B V j k) B.basisMatrix a) :=
  rounded_ok (u := j) (v := k) (rest_ok j k S) (second_ok j k S)
    (first_ok j k S) (coefficient_ok B V a hq j k)

end FlatnessBits.IntegerTable.Rows
