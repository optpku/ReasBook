/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableTerminal

namespace FlatnessBits.IntegerTable
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open AxisVisit (table table_spec)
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

open Stream (data)
open AxisVisit (each each_spec)
open RowDigit (combine)
open Forward.Elim (multiply multiply_ok)
attribute [local irreducible] AxisVisit.each FieldOffset.offset AxisProduct.entry
  Forward.Elim.multiply asSystem numerators

/-- Strip the last column of data (the center) in the original encoding. -/
def row := each (FieldOps.drop.seq InputAxis.height) cell
def side := InputAxis.height.seq InputAxis.binary
def basis := together (together side side) (each InputAxis.height row)
def center := each InputAxis.height offset

variable (M : Shape n) (a : Fin n → ℚ)
theorem basis_ok : basis.Emits (system M a) (data M) := by
  have hn := InputAxis.rows M a
  have hh := chain hn (InputAxis.encoded n)
  have hr (i : Fin n) : row.Emits (natural i.val ++ system M a) (rationals (M i)) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec (chain (skip _ _) hn) _ (SystemOffsets.matrix M a i)
  rw [data,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat hh hh) (each_spec hn _ hr)

theorem center_ok : center.Emits (system M a) (rationals a) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact each_spec (InputAxis.rows M a) _ (SystemOffsets.rhs M a)

def readBasis := together peek (FieldOps.drop.seq center)
def quotient := (combine (FieldOps.drop.seq convertShape) readBasis).seq multiply
def recover := combine (quotient.seq numerators) FieldOps.drop
def changed := ((combine FieldOps.drop asSystem).seq multiply).seq basis

variable (D : Shape n) (V : ZMatrix n)
local notation "W" => frame (data D) ++ system M a

theorem readBasis_ok : readBasis.Emits W (system D a) :=
  concat (peeked _ _) (chain (dropped _ _) (center_ok M a))

theorem quotient_ok (hm : IsUnit M.det) :
    quotient.Emits W (system (M⁻¹ * D) a) :=
  chain (concat (chain (chain (dropped _ _) (convert_ok M a hm)) (framed _))
    (readBasis_ok M a D)) (multiply_ok M⁻¹ a D)

theorem recover_ok (hm : IsUnit M.det) :
    recover.Emits (frame (data (change M V)) ++ system M a) (state V M a) := by
  have h := quotient_ok M a (change M V) hm
  rw [change,← Matrix.mul_assoc,Matrix.nonsing_inv_mul M hm,Matrix.one_mul] at h
  exact concat (chain (chain h (numerators_ok V a)) (framed _)) (dropped _ _)

theorem changed_ok :
    changed.Emits (state V M a) (data (change M V)) :=
  chain (chain (concat (chain (dropped _ _) (framed _)) (system_ok V M a))
    (multiply_ok M a (cast V))) (basis_ok (change M V) a)

end FlatnessBits.IntegerTable
