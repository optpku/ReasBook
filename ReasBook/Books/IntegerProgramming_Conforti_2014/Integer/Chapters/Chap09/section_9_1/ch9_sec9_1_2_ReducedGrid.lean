/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScaledLoop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedQuotient
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReductionSum

/-! Form the scalar table with word reduction before assembling the grid.
Each occurrence incurs its own quotient cost, including repeated values.
The product lists and matrix assembly remain host operations. -/
namespace FlatnessBits.ReducedGrid
open RationalGrid

def eval : List (ℤ × ℕ) → Option (List ℚ × ℕ)
  | [] => some ([], 0)
  | (x,d) :: ps => do
    let (q,t) ← ReducedQuotient.run x ↑(d + 1)
    let (qs,u) ← eval ps
    return (q :: qs,t + u)

def charge (p : ℤ × ℕ) := ReducedQuotient.cost p.1 ↑(p.2 + 1)

def cost (j : ℕ) := ((WordGrid.pairs j).map charge).sum

theorem eval_spec (ps : List (ℤ × ℕ)) :
    eval ps = some (ps.map (fun p ↦ (p.1 : ℚ) / ↑(p.2 + 1)), (ps.map charge).sum) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,d⟩ := p
    rw [eval, ReducedQuotient.execution, ih]
    rfl

def run (d j : ℕ) : Option (List (Data d) × ℕ) := do
  let (qs,t) ← eval (WordGrid.pairs j)
  let vs := vectors qs d
  return ((vectors vs d ×ˢ vs).map (fun p ↦ (Matrix.of p.1, p.2)), t)

theorem execution (d j : ℕ) : run d j = some (grid d j, cost j) := by
  rw [run, eval_spec]
  rfl

def table (d j : ℕ) := (run d j).get (by rw [execution]; rfl)

theorem table_spec (d j : ℕ) : table d j = (grid d j,cost j) :=
  Option.get_of_eq_some _ (execution d j)

theorem simulate (d j : ℕ) :
    (table d j).1 = (ScaledLoop.table d j).1 ∧
      ReductionBudget.Covers (table d j).2 (ScaledLoop.table d j).2 := by
  rw [table_spec, ScaledLoop.table_spec]
  refine ⟨rfl,?_⟩
  exact ReductionBudget.list (WordGrid.pairs j) (f := charge) (g := WordGrid.charge)
    fun p ↦ ReductionBudget.quotient p.1 ↑(p.2 + 1)

end FlatnessBits.ReducedGrid
