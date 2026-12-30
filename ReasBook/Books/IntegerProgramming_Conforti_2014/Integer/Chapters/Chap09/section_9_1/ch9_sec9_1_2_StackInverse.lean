/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackVertex

namespace FlatnessBits.StackInverse
open Polynomial EncodingSize
variable {n : ℕ} (B : Columns.Shape n)

private def unitVec (j : Fin n) : Fin n → ℚ := Pi.single j 1

def run : Option (Columns.Shape n × ℕ) := do
  let (cols,t) ← FractionValue.tabulate n (fun j ↦ StackVertex.run B (unitVec j) id)
  return (Matrix.of (fun i j ↦ cols j i),t)

def cost := ∑ j, StackVertex.cost B (unitVec j) id

theorem execution (h : IsUnit B.det) :
    run B = some (Checked.shapeInverse B, cost B) := by
  have hc (j : Fin n) : StackVertex.run B (unitVec j) id =
      some ((Checked.shapeInverse B).col j, StackVertex.cost B (unitVec j) id) := by
    rw [StackVertex.execution _ _ _ (by simpa using h)]
    simp only [VertexTest.candidate,unitVec,Matrix.submatrix_id_id,Function.comp_id,
      Matrix.mulVec_single_one]
  rw [run, FractionValue.tabulate_spec _ _ _ _ hc]
  rfl


def raw := Matrix.of (fun i j ↦ StackVertex.raw B (unitVec j) id i)

theorem raw_spec : run B = some (raw B, cost B) := by
  rw [run, FractionValue.tabulate_spec n _ _ _ (fun j ↦ StackVertex.raw_spec B (unitVec j) id)]
  rfl

theorem old_spec : ReducedInverse.run B = some (raw B, ReducedInverse.cost B) := by
  have h := FractionValue.tabulate_spec n _ _ _ (fun j ↦ StackVertex.old_spec B (unitVec j) id)
  exact (show (do
    let (cols,t) ← FractionValue.tabulate n (fun j ↦ ReducedVertex.run B (unitVec j) id)
    pure (Matrix.of (fun i j ↦ cols j i),t)) = some (raw B, ReducedInverse.cost B) from by rw [h]; rfl)

theorem comparison : StackFrames.Compared (ReducedInverse.cost B) (cost B) :=
  StackFrames.sum_cost fun j ↦ StackVertex.comparison B (unitVec j) id

theorem same {W : Columns.Shape n} {r : ℕ} (h : ReducedInverse.run B = some (W, r)) :
    ∃ s, run B = some (W, s) ∧ r ≤ s ∧ s ≤ 3 * r := by
  rw [old_spec] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨_, raw_spec B, comparison B⟩

end FlatnessBits.StackInverse
