/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableBasis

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
open VertexQuotient (literal constantQ)
attribute [local irreducible] AxisVisit.each basis changed recover

def appendZeros := together copyBits (each InputAxis.height (literal 0))

variable (M : Shape n)

theorem height_ok : InputAxis.height.Emits (data M) (QueueCount.marks n) := by
  rw [data,List.append_assoc]
  apply InputAxis.read_count
  rw [List.length_append,flat_length]
  have h : n*n ≤ ∑ i, (rationals (M i)).length := by
    calc
      n*n = ∑ _i : Fin n, n := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [rationals_length]; omega
  have hn : n ≤ n*n := by nlinarith
  omega

theorem append_ok : appendZeros.Emits (data M) (system M 0) := by
  have h : (each InputAxis.height (literal 0)).Emits (data M)
      (rationals (0 : Fin n → ℚ)) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec (height_ok M) _ (fun _ => constantQ 0 _)
  exact concat (copy_spec _) h

/-- The second copy of the input carries the center through the product. -/
def withInput (f : BitRoutine) := RowDigit.combine (basis.seq f) copyBits
def coordinates (f : BitRoutine) := (withInput f).seq recover
def outputBasis (g : BitRoutine) := (appendZeros.seq g).seq changed

variable (a : Fin n → ℚ) (V : ZMatrix n)

theorem coordinates_ok {f : BitRoutine} (hm : IsUnit M.det)
    (h : f.Emits (data M) (data (change M V))) :
    (coordinates f).Emits (system M a) (state V M a) :=
  chain (concat (chain (chain (basis_ok M a) h) (framed _)) (copy_spec _)) (recover_ok M a V hm)

theorem output_ok {g : BitRoutine} (h : g.Emits (system M 0) (state V M 0)) :
    (outputBasis g).Emits (data M) (data (change M V)) :=
  chain (chain (append_ok M) h) (changed_ok M 0 V)

end FlatnessBits.IntegerTable
