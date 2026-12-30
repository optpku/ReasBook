/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetPolynomial

/-! Form the inner matrix by word multiplications. The factor is the
dimension-dependent rational constant in the textbook inclusion. -/
namespace FlatnessBits.WordScale
open FlatnessGeometry Polynomial FractionExpr
open Columns (Shape)
variable {n : ℕ} (C : Shape n)

def entry (i j : Fin n) : Expr := .mul (.lit ((n : ℚ) + 1)) (.lit (C i j))

def ticks (i j : Fin n) := FractionEval.charge (weight (entry C i j)) (entry C i j)
def cost := ∑ i, ∑ j, ticks C i j

def run : Option (Shape n × ℕ) := do
  let (rows,t) ← FractionValue.tabulate n (fun i ↦
    FractionValue.tabulate n (fun j ↦ FractionValue.eval (entry C i j)))
  return (Matrix.of rows,t)

theorem execution : run C = some (innerMatrix C,cost C) := by
  have hr (i : Fin n) := FractionValue.tabulate_spec n
    (fun j ↦ FractionValue.eval (entry C i j)) ((innerMatrix C) i) (ticks C i)
    (fun j ↦ FractionValue.execution (entry C i j))
  unfold run
  rw [FractionValue.tabulate_spec n _ (fun i ↦ innerMatrix C i) (fun i ↦ ∑ j, ticks C i j) hr]
  rfl

noncomputable def envelope (d : ℕ) : Polynomial ℕ :=
  Polynomial.C d * (Polynomial.C d *
    WordPolynomial.limit (Polynomial.C (EncodingSize.rational ((d : ℚ)+1)) + X + 6))

theorem bound (a : Fin n → ℚ) :
    cost C ≤ (envelope n).eval (rational_linear_system_encoding_size C a) := by
  let k := EncodingSize.rational ((n : ℚ)+1) + rational_linear_system_encoding_size C a + 6
  have hw (i j : Fin n) : ticks C i j ≤ FractionCost.limit k := by
    have := WordRows.entry_size C a i j
    refine (FractionValue.bound (entry C i j)).trans (FractionCost.mono ?_)
    simp only [entry,weight,k]
    omega
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, FractionCost.limit k :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hw i j
    _ = _ := by simp [envelope,WordPolynomial.limit_eval,k]

end FlatnessBits.WordScale
