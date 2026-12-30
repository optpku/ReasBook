/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionEntry
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionValue

/-! Execute all entries of an elimination table for an arbitrary list of
row tags. Arithmetic counts exclude decoding and construction of the table. -/
namespace FlatnessBits.ProjectionTable
open FractionExpr ProjectionEntry FractionValue

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
variable (rs : List (Projection.Index m))

def col (v : Fin m → ℚ) :=
  tabulate rs.length (fun i ↦ FractionValue.eval (entry A v (rs.get i)))

def colCost (v : Fin m → ℚ) :=
  ∑ i : Fin rs.length, let e := entry A v (rs.get i); FractionEval.charge (weight e) e

theorem col_spec (v : Fin m → ℚ) :
    col A rs v = some ((fun i ↦ Projection.combine A v (rs.get i)),colCost A rs v) := by
  unfold col colCost
  apply tabulate_spec
  intro i
  rw [FractionValue.execution, correct]

def run : Option (Projection.System n × ℕ) := do
  let (vs,t) ← tabulate n (fun j ↦ col A rs (fun r ↦ A r j.castSucc))
  let (u,t') ← col A rs b
  return (⟨rs.length, Matrix.of fun i j ↦ vs j i, u⟩,t+t')

def cost := (∑ j : Fin n, colCost A rs (fun r ↦ A r j.castSucc)) + colCost A rs b

theorem execution : run A b (Projection.rows A) =
    some (Projection.step A b,cost A b (Projection.rows A)) := by
  have h := tabulate_spec n (fun j ↦ col A (Projection.rows A) (fun r ↦ A r j.castSucc))
    (fun j i ↦ Projection.combine A (fun r ↦ A r j.castSucc) ((Projection.rows A).get i))
    (fun j ↦ colCost A (Projection.rows A) (fun r ↦ A r j.castSucc))
    (fun _ ↦ col_spec _ _ _)
  unfold run
  rw [h]
  simp only [Option.bind_eq_bind,Option.bind_some,col_spec]
  rfl

theorem col_bound (v : Fin m → ℚ) (k : ℕ)
    (ha : ∀ i, EncodingSize.rational (A i (Fin.last n)) ≤ k)
    (hv : ∀ i, EncodingSize.rational (v i) ≤ k) :
    colCost A rs v ≤ rs.length * FractionCost.limit (4*k+14) := by
  calc
    _ ≤ ∑ _ : Fin rs.length, FractionCost.limit (4*k+14) :=
      Finset.sum_le_sum fun i _ ↦
        (FractionValue.bound _).trans (FractionCost.mono (width A v k ha hv (rs.get i)))
    _ = _ := by simp

theorem bound (k : ℕ) (h : Projection.Fits (⟨m, A, b⟩ : Projection.System (n + 1)) k) :
    cost A b rs ≤ (n + 1) * (rs.length * FractionCost.limit (4*k+14)) := by
  rw [Nat.succ_mul]
  refine Nat.add_le_add ?_ (col_bound A rs b k (fun i ↦ h.1 i _) h.2)
  calc
    _ ≤ ∑ _ : Fin n, rs.length * FractionCost.limit (4*k+14) :=
      Finset.sum_le_sum fun j _ ↦ col_bound A rs _ k (fun i ↦ h.1 i _) (fun i ↦ h.1 i j.castSucc)
    _ = _ := by simp

end FlatnessBits.ProjectionTable
