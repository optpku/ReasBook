/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionTable
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSigns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionBits

/-! Real projection with word arithmetic. The recursive call consumes the
computed table. The reference projection occurs only in the specification
and the formula for the subtotal of executed arithmetic instructions. -/
namespace FlatnessBits.WordProjection
variable {n m : ℕ}

def step (s : Projection.System (n + 1)) : Option (Projection.System n × ℕ) := do
  let (rs,t) ← ProjectionSigns.rows s.A
  let (z,u) ← ProjectionTable.run s.A s.b rs
  return (z,t+u)

def stepCost (s : Projection.System (n + 1)) :=
  ProjectionSigns.cost s.A + ProjectionTable.cost s.A s.b (Projection.rows s.A)

theorem step_spec (s : Projection.System (n + 1)) :
    step s = some (Projection.step s.A s.b,stepCost s) := by
  simp [step,ProjectionSigns.execution,ProjectionTable.execution,stepCost]

theorem step_bound (s : Projection.System (n + 1)) (r k : ℕ) (hr : s.m ≤ r)
    (hk : Projection.Fits s k) :
    stepCost s ≤ r * (2 * FractionCost.limit (k + 8)) +
      (n + 1) * ((r*r+r) * FractionCost.limit (4*k+14)) := by
  have h := (Projection.row_count s.A).trans (Nat.add_le_add (Nat.mul_le_mul hr hr) hr)
  exact Nat.add_le_add
    ((ProjectionSigns.bound s.A k (fun i ↦ hk.1 i _)).trans (Nat.mul_le_mul_right _ hr))
    ((ProjectionTable.bound s.A s.b _ k hk).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)))

def first : {n : ℕ} → Projection.System (n + 1) → Option (Projection.System 1 × ℕ)
  | 0,s => some (s,0)
  | _+1,s => do
    let (z,t) ← step s
    let (v,u) ← first z
    return (v,t+u)

def cost : {n : ℕ} → Projection.System (n + 1) → ℕ
  | 0,_ => 0
  | _+1,s => stepCost s + cost (Projection.step s.A s.b)

theorem execution (s : Projection.System (n + 1)) :
    first s = some (Projection.first s,cost s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [first,step_spec,ih,Projection.first,cost]

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def graph : Projection.System (n + 1) := ⟨m+2,Graph.mat A d,Graph.rhs b⟩
def project := first (graph A b d)

theorem project_spec :
    project A b d = some (Projection.project A b d,cost (graph A b d)) :=
  execution _

theorem values (z : Projection.System 1) (t : ℕ) (h : project A b d = some (z, t)) :
    Projection.values z = integral_direction_linear_form d '' rational_matrix_polyhedron A b := by
  rw [project_spec,Option.some.injEq,Prod.mk.injEq] at h
  rw [← h.1,Projection.project_spec]

end FlatnessBits.WordProjection
