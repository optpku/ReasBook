/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TwoSigns

/-! Coordinate projections for the boundedness test, including all
elimination arithmetic and both final sign scans. -/
namespace FlatnessBits.WordBounded
open ProjectionPolynomial Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def coord (j : Fin n) : Option (Bool × ℕ) := do
  let (z,t) ← WordProjection.project A b (Pi.single j 1)
  let (ok,u) ← TwoSigns.test z
  return (ok,t+u)

def coordCost (j : Fin n) := WordProjection.cost (WordProjection.graph A b (Pi.single j 1)) +
  TwoSigns.cost (BoundedTest.coord A b j)

theorem coord_spec (j : Fin n) :
    coord A b j = some (BoundedTest.twoSided (BoundedTest.coord A b j),coordCost A b j) := by
  simp [coord,WordProjection.project_spec,TwoSigns.execution,coordCost,BoundedTest.coord]

def check : Option (Bool × ℕ) := do
  let (flags,t) ← FractionValue.tabulate n (coord A b)
  return (decide (∀ i, flags i = true), t)

def cost := ∑ j, coordCost A b j

theorem execution : check A b = some (BoundedTest.check A b,cost A b) := by
  unfold check
  rw [FractionValue.tabulate_spec _ _ _ _ (coord_spec A b)]
  rfl

theorem single_size (j : Fin n) : EncodingSize.integerVector (Pi.single j (1 : ℤ)) ≤ n * 2 := by
  rw [EncodingSize.integerVector_eq_sum]
  calc
    _ ≤ ∑ _ : Fin n, 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Pi.single_apply]
      split <;> decide
    _ = _ := by simp

theorem coord_bound (j : Fin n) :
    coordCost A b j ≤ (poly n).eval (rational_linear_system_encoding_size A b + n*2) := by
  obtain ⟨w,hw,ht⟩ := graph_bound A b (Pi.single j 1)
  refine le_trans ?_ (ht.trans (evalMono _ (Nat.add_le_add_left (single_size j) _)))
  refine Nat.add_le_add_left ?_ _
  apply (TwoSigns.bound _ _ hw).trans
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) (FractionCost.mono (by omega)))

noncomputable def envelope (n : ℕ) := C n * (poly n).comp (X+C (n*2))

theorem bound :
    cost A b ≤ (envelope n).eval (rational_linear_system_encoding_size A b) := by
  simp only [envelope,eval_mul,eval_C,eval_comp,eval_add,eval_X]
  calc
    _ ≤ ∑ _ : Fin n, (poly n).eval (rational_linear_system_encoding_size A b + n*2) :=
      Finset.sum_le_sum fun j _ ↦ coord_bound A b j
    _ = _ := by simp

theorem certified :
    ∃ t, check A b = some (BoundedTest.check A b,t) ∧
      t ≤ (envelope n).eval (system A b).length := by
  exact ⟨_,execution A b,(bound A b).trans (evalMono _ (size_bounds A b).1)⟩

end FlatnessBits.WordBounded
