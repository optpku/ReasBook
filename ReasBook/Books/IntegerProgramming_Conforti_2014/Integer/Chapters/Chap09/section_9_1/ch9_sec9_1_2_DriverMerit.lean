/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverProduct

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

open FieldBranch (selected tagged branch)
attribute [local irreducible] DriverProduct.routine AxisInner.testRows TrialBits.le
  BallObjective.diagCode GaugeProduct.difference

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)


def diagonalProduct := (AxisVisit.table InputAxis.height BallObjective.diagCode).seq
  DriverProduct.routine
def absolute := SharpChoice.choose VertexConstraint.sign
  (GaugeProduct.difference (literal 0) copyBits) copyBits
def grade := SharpChoice.choose AxisInner.testRows
  (FieldOps.drop.seq (diagonalProduct.seq absolute)) (literal (-1))

theorem product_ok (D : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    diagonalProduct.Emits (system D x) (rational (∏ i, D i i)) := by
  let u := fun i => D i i
  have h := DriverProduct.multiplied (List.ofFn u)
  rw [List.prod_ofFn] at h
  refine chain (AxisVisit.table_spec (InputAxis.rows D x) (rational ∘ u)
    (BallObjective.diagonal D x)) ?_
  simpa only [VertexTuples.blocks, AxisSum.tape, List.ofFn_eq_map, List.flatMap_map,
    Function.comp_def] using h

theorem abs_ok (x : ℚ) : absolute.Emits (rational x) (rational |x|) := by
  have h := SharpChoice.taken (VertexConstraint.negative x)
    (GaugeProduct.minus (constantQ 0 _) (copy_spec _)) (copy_spec _)
  by_cases he : x < 0
  · simpa [absolute,he,abs_of_neg he] using h
  · simpa [absolute,he,abs_of_nonneg (le_of_not_gt he)] using h

theorem grade_ok (z : Space n ℚ) :
    grade.Emits (Central.input A b z) (rational (merit A b z)) := by
  have h := SharpChoice.taken (AxisInner.tested_all A b (mat z) (vec z))
    (chain (dropped _ _) (chain (product_ok (mat z) (vec z)) (abs_ok _))) (constantQ (-1) _)
  by_cases he : feasible A b z
  · have ha := (BallCut.all_safe A b (mat z) (vec z)).mp he
    simpa only [grade, merit, if_pos he, decide_eq_true ha, if_true] using h
  · have ha := mt (BallCut.all_safe A b (mat z) (vec z)).mpr he
    simpa only [grade, merit, if_neg he, decide_eq_false ha, Bool.false_eq_true, if_false] using h

end FlatnessBits.Driver
