/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackFrames

namespace FlatnessBits.StackScale
open FlatnessGeometry Columns ReductionBudget
variable {n : ℕ} (C : Shape n)

def cost := ∑ i, ∑ j, StackFrames.cost (WordScale.entry C i j)

def run : Option (Shape n × ℕ) := do
  let (rows, t) ← FractionValue.tabulate n fun i ↦
    FractionValue.tabulate n fun j ↦ StackFrames.scalar (WordScale.entry C i j)
  return (Matrix.of rows, t)

theorem execution : run C = some (innerMatrix C, cost C) := by
  have hr (i : Fin n) := FractionValue.tabulate_spec n
    (fun j ↦ StackFrames.scalar (WordScale.entry C i j)) ((innerMatrix C) i)
    (fun j ↦ StackFrames.cost (WordScale.entry C i j))
    (fun j ↦ StackFrames.execution (WordScale.entry C i j))
  rw [run, FractionValue.tabulate_spec n _ (fun i ↦ innerMatrix C i)
    (fun i ↦ ∑ j, StackFrames.cost (WordScale.entry C i j)) hr]
  rfl

theorem comparison : StackFrames.Compared (ReducedScale.cost C) (cost C) :=
  StackFrames.sum_cost fun i ↦ StackFrames.sum_cost fun j ↦
    StackFrames.scalar_cost (WordScale.entry C i j)

end FlatnessBits.StackScale
