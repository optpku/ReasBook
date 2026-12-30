/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexLength
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordQuotient

/-! Recover the rational intersection of selected rows. Compute the common
determinant once, then evaluate one replacement determinant and one quotient
per coordinate. Counts include the arithmetic subcalls only. -/

namespace FlatnessBits.WordVertex
open FractionExpr DetRows Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : Fin n → Fin m)

def run : Option ((Fin n → ℚ) × ℕ) := do
  let (d,t) ← FractionValue.eval (denom A r)
  let (x,u) ← FractionValue.tabulate n (fun j ↦ do
    let (c,v) ← FractionValue.eval (coord A b r j)
    let (q,w) ← WordQuotient.run c d
    return (q,v+w))
  return (x,t+u)

def ticks (e : Expr) := FractionEval.charge (weight e) e

def cost := ticks (denom A r) + ∑ j, (ticks (coord A b r j) +
  WordQuotient.cost (val (coord A b r j)) (val (denom A r)))

theorem execution (hu : IsUnit (A.submatrix r id).det) :
    run A b r = some (VertexTest.candidate A b r, cost A b r) := by
  let f (j : Fin n) : Option (ℚ × ℕ) := do
    let (c,v) ← FractionValue.eval (coord A b r j)
    let (q,w) ← WordQuotient.run c (val (denom A r))
    return (q,v+w)
  let t (j : Fin n) := ticks (coord A b r j) +
    WordQuotient.cost (val (coord A b r j)) (val (denom A r))
  have hf (j : Fin n) : f j = some (VertexTest.candidate A b r j, t j) := by
    simp only [f, t, FractionValue.execution, Option.bind_eq_bind, Option.bind_some,
      WordQuotient.execution, coord_val A b r hu, denom_val, mul_div_cancel_right₀ _ hu.ne_zero]
    rfl
  have ht := FractionValue.tabulate_spec n f (VertexTest.candidate A b r) t hf
  unfold f at ht
  simp only [run, FractionValue.execution (denom A r), Option.bind_eq_bind, Option.bind_some]
  simp only [Option.bind_eq_bind] at ht
  rw [ht]
  rfl

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : Fin n → Fin m),
    cost A b r ≤ p.eval (n + rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := DetExpr.entry_bound n
  refine ⟨WordPolynomial.limit p +
    C n * (WordPolynomial.limit p + WordPolynomial.limit (2 * (2*p) + 6)), ?_⟩
  intro m A b r
  let s := n + rational_linear_system_encoding_size A b
  have hA (i : Fin m) (j : Fin n) : EncodingSize.rational (A i j) ≤ s := by
    have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have he : EncodingSize.rational (A i j) ≤ EncodingSize.rationalVector (A i) :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (A i k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    unfold s rational_linear_system_encoding_size
    omega
  have hb (i : Fin m) : EncodingSize.rational (b i) ≤ s := by
    have he : EncodingSize.rational (b i) ≤ EncodingSize.rationalVector b :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (b k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    unfold s rational_linear_system_encoding_size
    omega
  have hd : weight (denom A r) ≤ p.eval s := hp _ _ fun i j ↦ hA (r i) j
  have hc (j : Fin n) : weight (coord A b r j) ≤ p.eval s := by
    apply hp
    intro i k
    by_cases h : k = j
    · subst k
      rw [Matrix.updateCol_self]
      exact hb (r i)
    · rw [Matrix.updateCol_ne h]
      exact hA (r i) k
  simp only [cost, eval_add, eval_mul, eval_C, eval_ofNat, WordPolynomial.limit_eval]
  refine Nat.add_le_add ((FractionValue.bound _).trans (FractionCost.mono hd)) ?_
  rw [show n * _ = ∑ _ : Fin n, (FractionCost.limit (p.eval s) +
    FractionCost.limit (2 * (2*p.eval s) + 6)) by simp [s]]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.add_le_add ((FractionValue.bound _).trans (FractionCost.mono (hc j)))
    (WordQuotient.cost_le _ _ _ ((VertexLength.reduced_size _).trans (Nat.mul_le_mul_left 2 (hc j)))
      ((VertexLength.reduced_size _).trans (Nat.mul_le_mul_left 2 hd)))

end FlatnessBits.WordVertex
