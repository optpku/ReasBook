/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableStream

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

open AxisPair (fetch fetched)
open AxisInverse (sameIndex compare)
open RowArithmetic (constInt constant)
open RowDigit (combine)
attribute [local irreducible] sameIndex write SharpChoice.choose

def here := peek.seq (wrap false)
def secondIndex := FieldOps.drop.seq here
def rest := FieldOps.drop.seq FieldOps.drop
def lift (f : BitRoutine) := rest.seq f
def ask (i j s : BitRoutine) := together j (together i s)
def eqCode (i j : BitRoutine) := (ask i j copyBits).seq sameIndex
def atCode (s i j : BitRoutine) := (ask i j s).seq fetch

variable {s : Bits} {f g h : BitRoutine}

theorem here_ok (k : ℕ) (w : Bits) : here.Emits (natural k ++ w) (natural k) := by
  rw [FramePair.natural_frame]
  exact chain (peeked _ _) (framed _)

theorem first_ok (i j : Fin n) (w : Bits) :
    here.Emits (query j.val i.val w) (natural j.val) :=
  here_ok _ _

theorem second_ok (i j : Fin n) (w : Bits) :
    secondIndex.Emits (query j.val i.val w) (natural i.val) :=
  chain (skip _ _) (here_ok _ _)

theorem rest_ok (i j : Fin n) (w : Bits) : rest.Emits (query j.val i.val w) w :=
  chain (skip _ _) (skip _ _)

theorem lifted {y : Bits} (i j : Fin n) (hf : f.Emits s y) :
    (lift f).Emits (query j.val i.val s) y :=
  chain (rest_ok i j _) hf

theorem equal {i j : Fin n} (hf : f.Emits s (natural i.val)) (hg : g.Emits s (natural j.val)) :
    (eqCode f g).Emits s [decide (i = j)] :=
  chain (concat hg (concat hf (copy_spec _))) (compare _ i j)

theorem read_at {V : ZMatrix n} {M : Shape n} {a : Fin n → ℚ} {i j : Fin n}
    (hf : f.Emits s (state V M a)) (hg : g.Emits s (natural i.val))
    (hh : h.Emits s (natural j.val)) : (atCode f g h).Emits s (integer (V i j)) :=
  chain (concat hh (concat hg hf)) (fetched V M a i j)

def identityCell := SharpChoice.choose sameIndex (constInt 1) (constInt 0)
def beginTable := combine (write InputAxis.height identityCell) copyBits

theorem identity_ok (s : Bits) (i j : Fin n) :
    identityCell.Emits (query j.val i.val s) (integer ((1 : ZMatrix n) i j)) := by
  have h := SharpChoice.taken (compare s i j) (constant 1 _) (constant 0 _)
  by_cases hij : i = j <;> simpa [identityCell, Matrix.one_apply, hij] using h

theorem begin_ok (M : Shape n) (a : Fin n → ℚ) :
    beginTable.Emits (system M a) (state 1 M a) :=
  concat (chain (write_ok (InputAxis.rows M a) 1 (identity_ok _)) (framed _)) (copy_spec _)

end FlatnessBits.IntegerTable
