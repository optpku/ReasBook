/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisMaximum

/-! The two output branches of FromReduction.solve. No parameter of
the finite program depends on the dimension or on either change matrix. -/
namespace FlatnessBits.AxisAnswer
open Binary BitRoutine Columns AxisPair AxisMaximum FieldBranch
open MatrixCommit (copy_spec)
open GraphJoin (concat)
open FromReduction (solve)
attribute [local irreducible] AxisEnergy.test AxisVisit.table AxisColumn.record
  AxisMaximum.routine AxisPoint.vectorCode
variable {n : ℕ} (U V : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)

def table := AxisVisit.table dim AxisColumn.record
def direction := table.seq AxisMaximum.routine
def routine := SharpChoice.choose AxisEnergy.test (tag false AxisPoint.vectorCode)
  (tag true direction)

theorem tabulated : table.Emits (input U V M a)
    (tape (square (change M V)) (fun i => vector (U i)) (List.finRange n)) := by
  have h := AxisVisit.table_spec (dim_ok U V M a) _ (AxisColumn.recorded U V M a)
  rw [VertexTuples.blocks,List.ofFn_eq_map,List.flatMap_map] at h
  exact h

theorem directed (h : n ≠ 0) :
    ∃ j, longest (change M V) = some j ∧
      direction.Emits (input U V M a) (vector (U j)) := by
  have ht := tabulated U V M a
  unfold longest
  cases he : List.finRange n with
  | nil => exact (h (by simpa using congrArg List.length he)).elim
  | cons i is =>
    rw [he] at ht
    obtain ⟨j,hj,hr⟩ := maximum (square (change M V)) (fun i => vector (U i)) i is
    exact ⟨j,hj,chain ht hr⟩

theorem output :
    routine.Emits (input U V M a) (encodeAnswer (solve M a U V)) := by
  have ht := AxisEnergy.tested U V M a
  refine chain (concat ht (copy_spec _)) (selected _ _ _ ?_)
  unfold solve
  dsimp only
  cases he : PointTest.check M a (RoundPoint.point a U V) with
  | true => exact tagged false (AxisPoint.vector_ok U V M a)
  | false =>
    have hn : n ≠ 0 := by
      intro hz
      subst n
      simp [PointTest.check,PointTest.energy] at he
    obtain ⟨j,hj,hr⟩ := directed U V M a hn
    rw [hj]
    exact tagged true hr

end FlatnessBits.AxisAnswer
