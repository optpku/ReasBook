/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisInnerCost

/-! Read both integer coordinate changes, the shape and the center from
the existing framed tables. Binary addresses are expanded inside the code. -/
namespace FlatnessBits.AxisPair
open Binary BitRoutine FieldOps FieldOffset Columns SharpState QueueCount
open AxisProduct (skip)
open GraphJoin (concat)
open RowAccess (indexed)
open RestoreSize (matrixSize)
attribute [local irreducible] InputAxis.height AxisState.load AxisState.center AxisState.shape
variable {n : ℕ} (U V : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)

def input := frame (entries U) ++ state V M a

theorem length : (input U V M a).length =
    16 * (matrixSize U + matrixSize V) + 8 * (n * n) + 4 * n + 2 + (system M a).length := by
  have h := SharpState.size U M a
  rw [state,List.length_append] at h
  rw [input,List.length_append,SharpState.size]
  omega

def index := RowDigit.combine InputAxis.height drop

theorem index_ok (k : ℕ) (s : Bits) (h : k ≤ s.length) :
    index.Emits (natural k ++ s) (indexed k s) :=
  concat (chain (InputAxis.read_count _ _ h) (DescentPacket.framed _)) (skip _ _)

def fetch := index.tail.seq (index.seq AxisState.load)

theorem fetched (i j : Fin n) : fetch.Emits (query j.val i.val (state U M a)) (integer (U i j)) := by
  have h : n ≤ (state U M a).length := by rw [SharpState.size]; omega
  have hi := index_ok i.val _ (i.isLt.le.trans h)
  have hj := index_ok j.val (indexed i.val (state U M a)) (by
    rw [indexed,List.length_append]; omega)
  exact chain (carry j.val hi) (chain hj (AxisState.loaded U M a i j))

def firstTable := drop.tail.tail.tail.seq fetch
def secondTable := drop.tail.tail.seq fetch
def coeff := drop.tail.tail.seq AxisState.shape
def center := drop.tail.seq AxisState.center
def dim := drop.seq (drop.seq InputAxis.height)
def rowDim := drop.seq dim

theorem first_ok (i j : Fin n) :
    firstTable.Emits (query j.val i.val (input U V M a)) (integer (U i j)) :=
  chain (carry _ (carry _ (second _ (dropped _ _)))) (fetched U M a i j)

theorem second_ok (i j : Fin n) :
    secondTable.Emits (query j.val i.val (input U V M a)) (integer (V i j)) :=
  chain (carry _ (carry _ (dropped _ _))) (fetched V M a i j)

theorem coeff_ok (i j : Fin n) :
    coeff.Emits (query j.val i.val (input U V M a)) (rational (M i j)) :=
  chain (carry _ (carry _ (dropped _ _))) (AxisState.shaped V M a i j)

theorem center_ok (i : Fin n) :
    center.Emits (natural i.val ++ input U V M a) (rational (a i)) :=
  chain (carry _ (dropped _ _)) (AxisState.centered V M a i)

theorem dim_ok : dim.Emits (input U V M a) (marks n) :=
  chain (dropped _ _) (chain (dropped _ _) (InputAxis.rows M a))

theorem count (i : Fin n) :
    rowDim.Emits (natural i.val ++ input U V M a) (marks n) :=
  chain (skip _ _) (dim_ok U V M a)

def withoutRow (f : BitRoutine) := drop.tail.seq f

theorem ignore_row {x y : Bits} {f : BitRoutine} (i j : ℕ)
    (h : f.Emits (natural j ++ x) y) : (withoutRow f).Emits (query j i x) y :=
  chain (carry _ (skip _ _)) h

end FlatnessBits.AxisPair
