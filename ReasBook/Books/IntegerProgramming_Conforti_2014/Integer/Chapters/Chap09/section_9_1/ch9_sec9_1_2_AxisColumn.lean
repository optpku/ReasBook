/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisEnergy

/-! For each column of the transformed matrix, pair its squared norm
with the corresponding row of the inverse coordinate change. -/
namespace FlatnessBits.AxisColumn
open Binary BitRoutine FieldOps FieldOffset Columns AxisPair AxisFold
open AxisProduct (skip)
open GraphJoin (concat)
open scoped Matrix
attribute [local irreducible] AxisPair.coeff AxisPair.firstTable AxisPair.secondTable
  AxisFold.dot AxisVisit.each GaugeCheck.cast
variable {n : ℕ} (U V : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)

def left := drop.tail.tail.seq coeff
def right := (RowDigit.combine (drop.seq (drop.seq peek)) (drop.seq drop).tail).seq secondTable
def changed := dot (drop.seq rowDim) left (GaugeCheck.cast right)
def squareCode := dot rowDim changed changed
def payload := AxisVisit.each rowDim firstTable
def record := RowDigit.combine squareCode payload

theorem read_right (j i k : Fin n) :
    right.Emits (natural k.val ++ query i.val j.val (input U V M a)) (integer (V k j)) := by
  have h : (drop.seq (drop.seq peek)).Emits
      (natural k.val ++ query i.val j.val (input U V M a)) j.val.bits := by
    refine chain (skip _ _) (chain (skip _ _) ?_)
    rw [FramePair.natural_frame]
    exact peeked _ _
  have hj := chain h (DescentPacket.framed _)
  rw [← FramePair.natural_frame] at hj
  exact chain (concat hj (carry _ (chain (skip _ _) (skip _ _)))) (second_ok U V M a k j)

theorem transformed (j i : Fin n) :
    changed.Emits (query i.val j.val (input U V M a)) (rational (change M V i j)) :=
  evaluated (chain (skip _ _) (count U V M a j)) (M i) (fun k => (V k j : ℚ))
    (fun k => chain (carry _ (carry _ (skip _ _))) (coeff_ok U V M a i k))
    (fun k => GaugeCheck.as_rat (read_right U V M a j i k))

theorem squared (j : Fin n) :
    squareCode.Emits (natural j.val ++ input U V M a) (rational (square (change M V) j)) :=
  evaluated (count U V M a j) ((change M V).col j) ((change M V).col j)
    (transformed U V M a j) (transformed U V M a j)

theorem row (j : Fin n) :
    payload.Emits (natural j.val ++ input U V M a) (vector (U j)) := by
  rw [vector,List.ofFn_eq_map,List.flatMap_map]
  exact AxisVisit.each_spec (count U V M a j) _ (first_ok U V M a j)

theorem recorded (j : Fin n) : record.Emits (natural j.val ++ input U V M a)
    (frame (rational (square (change M V) j)) ++ vector (U j)) :=
  concat (chain (squared U V M a j) (DescentPacket.framed _)) (row U V M a j)

end FlatnessBits.AxisColumn
