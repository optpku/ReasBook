/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackQuotient
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInverse

namespace FlatnessBits.StackVertex
open FractionExpr DetRows Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : Fin n → Fin m)

def run : Option ((Fin n → ℚ) × ℕ) := do
  let (d,t) ← StackFrames.scalar (denom A r)
  let (x,u) ← FractionValue.tabulate n (fun j ↦ do
    let (c,v) ← StackFrames.scalar (coord A b r j)
    let (q,w) ← StackQuotient.run c d
    return (q,v+w))
  return (x,t+u)

def ticks (e : Expr) := StackFrames.cost e

def cost := ticks (denom A r) + ∑ j, (ticks (coord A b r j) +
  StackQuotient.cost (val (coord A b r j)) (val (denom A r)))


/-- Formula valid even when the determinant vanishes. Only the invertible
case is used to justify the mathematical vertex. -/
def raw (j : Fin n) := val (coord A b r j) / val (denom A r)

theorem raw_spec :
    run A b r = some (raw A b r, cost A b r) := by
  let f (j : Fin n) : Option (ℚ × ℕ) := do
    let (c,v) ← StackFrames.scalar (coord A b r j)
    let (q,w) ← StackQuotient.run c (val (denom A r))
    return (q,v+w)
  let t (j : Fin n) := ticks (coord A b r j) +
    StackQuotient.cost (val (coord A b r j)) (val (denom A r))
  have hf (j : Fin n) : f j = some (raw A b r j, t j) := by
    simp only [f, t, StackFrames.execution, Option.bind_eq_bind, Option.bind_some,
      StackQuotient.execution, raw]
    all_goals rfl
  have ht := FractionValue.tabulate_spec n f (raw A b r) t hf
  unfold f at ht
  simp only [run, StackFrames.execution (denom A r), Option.bind_eq_bind, Option.bind_some]
  simp only [Option.bind_eq_bind] at ht
  rw [ht]
  rfl

theorem old_spec :
    ReducedVertex.run A b r = some (raw A b r, ReducedVertex.cost A b r) := by
  let f (j : Fin n) : Option (ℚ × ℕ) := do
    let (c,v) ← ReducedValue.eval (coord A b r j)
    let (q,w) ← ReducedQuotient.run c (val (denom A r))
    return (q,v+w)
  let t (j : Fin n) := ReducedVertex.ticks (coord A b r j) +
    ReducedQuotient.cost (val (coord A b r j)) (val (denom A r))
  have hf (j : Fin n) : f j = some (raw A b r j, t j) := by
    simp only [f, t, ReducedValue.execution, Option.bind_eq_bind, Option.bind_some,
      ReducedQuotient.execution, raw]
    all_goals rfl
  have ht := FractionValue.tabulate_spec n f (raw A b r) t hf
  unfold f at ht
  simp only [ReducedVertex.run, ReducedValue.execution (denom A r), Option.bind_eq_bind, Option.bind_some]
  simp only [Option.bind_eq_bind] at ht
  rw [ht]
  rfl


theorem execution (hu : IsUnit (A.submatrix r id).det) :
    run A b r = some (VertexTest.candidate A b r, cost A b r) := by
  have he := (old_spec A b r).symm.trans (ReducedVertex.execution A b r hu)
  rw [raw_spec, (Prod.mk.inj (Option.some.inj he)).1]

open StackFrames

theorem comparison :
    Compared (ReducedVertex.cost A b r) (cost A b r) := by
  have hd := scalar_cost (denom A r)
  unfold cost ReducedVertex.cost ticks ReducedVertex.ticks
  have add {x y z w : ℕ} (h : Compared x y) (k : Compared z w) :
      Compared (x+z) (y+w) := by unfold Compared at *; omega
  exact add hd (sum_cost fun j ↦ add (scalar_cost _) (StackQuotient.comparison _ _))

end FlatnessBits.StackVertex
