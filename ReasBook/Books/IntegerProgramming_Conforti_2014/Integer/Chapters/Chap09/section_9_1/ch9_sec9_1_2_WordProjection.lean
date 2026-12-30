/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedQuotient

/-! Scalar projection coefficient for two supplied rational vectors.
Both inner products and the quotient include word-level normalization. -/
namespace FlatnessBits.WordOrthogonalRatio
open Polynomial FractionRows EncodingSize
open scoped Matrix
variable {n : ℕ}

def run (x y : Fin n → ℚ) : Option (ℚ × ℕ) := do
  let (a,t) ← ReducedValue.eval (dot x y)
  let (b,u) ← ReducedValue.eval (dot y y)
  let (q,v) ← ReducedQuotient.run a b
  return (q,t+u+v)

def cost (x y : Fin n → ℚ) : ℕ :=
  ReducedValue.cost (dot x y) + ReducedValue.cost (dot y y) +
    ReducedQuotient.cost (x ⬝ᵥ y) (y ⬝ᵥ y)

theorem execution (x y : Fin n → ℚ) :
    run x y = some (x ⬝ᵥ y / (y ⬝ᵥ y),cost x y) := by
  simp [run, ReducedValue.execution, dot_val, ReducedQuotient.execution, cost]

private theorem inner_bound (x y : Fin n → ℚ) (s : ℕ)
    (hx : rationalVector x ≤ s) (hy : rationalVector y ≤ s) :
    ReducedValue.cost (dot x y) ≤ ReducedValue.limit.eval (4 + 10*s) ∧
    EncodingSize.rational (x ⬝ᵥ y) ≤ 2*(4 + 10*s) := by
  have hn := vector_size_ge y
  refine ⟨(ReducedValue.bound _).trans (evalMono _ ?_), (VertexLength.dot_size x y).trans ?_⟩
  · rw [dot_weight]
    omega
  · omega

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x y : Fin n → ℚ),
    y ⬝ᵥ y ≠ 0 → ∃ t, run x y = some (x ⬝ᵥ y / (y ⬝ᵥ y),t) ∧
    t + EncodingSize.rational (x ⬝ᵥ y / (y ⬝ᵥ y)) ≤ p.eval (rationalVector x + rationalVector y) := by
  obtain ⟨p,hp⟩ := ReducedQuotient.polynomial
  let w : Polynomial ℕ := 4 + 10*X
  refine ⟨ReducedValue.limit.comp w + ReducedValue.limit.comp w +
    p.comp (2*w) + (4*(2*w) + 3),?_⟩
  intro n x y _
  let s := rationalVector x + rationalVector y
  have hx : rationalVector x ≤ s := Nat.le_add_right _ _
  have hy : rationalVector y ≤ s := Nat.le_add_left _ _
  obtain ⟨ht,ha⟩ := inner_bound x y s hx hy
  obtain ⟨hu,hb⟩ := inner_bound y y s hy hy
  refine ⟨cost x y, execution x y, ?_⟩
  simp only [cost,w,eval_add,eval_comp,eval_mul,eval_ofNat,eval_X]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht hu) (hp _ _ _ ha hb))
    (WordQuotient.size _ _ _ ha hb)

end FlatnessBits.WordOrthogonalRatio
