/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableSwap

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

open RowDigit (combine)
open SharpChoice (choose taken)
attribute [local irreducible] choose lift eqCode atCode write
  RowArithmetic.mul RowArithmetic.sub
variable {s : Bits} {src j k z : BitRoutine}
variable {V : ZMatrix n} {M : Shape n} {a : Fin n → ℚ} {u v : Fin n}

open RowArithmetic (mul sub multiplied subtracted)
attribute [local irreducible] rebuild

def updateCell (src j k z : BitRoutine) :=
  let old := atCode (lift src) secondIndex here
  let fromCol := atCode (lift src) secondIndex (lift k)
  choose (eqCode here (lift j)) (sub old (mul (lift z) fromCol)) old

def subtractColumn (src j k z : BitRoutine) := rebuild src (updateCell src j k z)

theorem subtract_ok {b : ℤ} (hs : src.Emits s (state V M a)) (hj : j.Emits s (natural u.val))
    (hk : k.Emits s (natural v.val)) (hz : z.Emits s (integer b)) :
    (subtractColumn src j k z).Emits s (state (V * Matrix.transvection v u (-b)) M a) := by
  apply rebuilt hs
  intro i l
  have h₁ := lifted i l hs
  have h₂ := second_ok i l s
  have ho := read_at (i := i) (j := l) h₁ h₂ (first_ok i l s)
  have hf := read_at (i := i) (j := v) h₁ h₂ (lifted i l hk)
  have h := taken (equal (i := l) (j := u) (first_ok i l s) (lifted i l hj))
    (subtracted ho (multiplied (lifted i l hz) hf)) ho
  by_cases he : l = u
  · subst l
    rw [Matrix.mul_transvection_apply_same,neg_mul,← sub_eq_add_neg]
    simpa [updateCell] using h
  · rw [Matrix.mul_transvection_apply_of_ne v u i l he]
    simpa [updateCell,he] using h

/-- Both indices and the rational scalar are read from the same input as the table. -/
def subtractRounded (src j k f : BitRoutine) :=
  subtractColumn src j k (f.seq LineNearest.nearest)

theorem rounded_ok {f : BitRoutine} {q : ℚ} (hs : src.Emits s (state V M a))
    (hj : j.Emits s (natural u.val)) (hk : k.Emits s (natural v.val))
    (hf : f.Emits s (rational q)) :
    (subtractRounded src j k f).Emits s (state (V * Matrix.transvection v u (-round q)) M a) :=
  subtract_ok (u := u) (v := v) hs hj hk (chain hf (LineNearest.evaluated q))

end FlatnessBits.IntegerTable
