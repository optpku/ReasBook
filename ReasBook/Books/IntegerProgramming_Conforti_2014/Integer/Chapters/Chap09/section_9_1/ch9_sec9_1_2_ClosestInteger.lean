/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexLength
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndpointFloor

/-! Round a rational to the nearest integer, breaking ties upward. The
word operations add one half before applying signed floor. The instruction
subtotal excludes host decoding, fraction normalization and word preparation. -/
namespace FlatnessBits.ClosestInteger
open Polynomial FractionExpr

def shift (x : ℚ) : Expr := .add (.lit x) (.lit (1 / 2))

def run (x : ℚ) : Option (ℤ × ℕ) := do
  let (z, t) ← FractionValue.eval (shift x)
  let (j, u) ← EndpointFloor.run z
  return (j, t + u)

def cost (x : ℚ) :=
  FractionEval.charge (weight (shift x)) (shift x) +
    EndpointFloor.cost (EncodingSize.rational (val (shift x)))

theorem execution (x : ℚ) : run x = some (round x, cost x) := by
  simp only [run, FractionValue.execution, Option.bind_eq_bind, Option.bind_some,
    EndpointFloor.execution, Option.pure_def, round_eq, cost]
  rfl

theorem certified : ∃ p : Polynomial ℕ, ∀ x : ℚ, ∃ t, run x = some (round x, t) ∧
    t ≤ p.eval (EncodingSize.rational x) := by
  let w : Polynomial ℕ := X + 2 + C (EncodingSize.rational (1 / 2) + 2) + 2
  refine ⟨WordPolynomial.limit w + EndpointFloor.bound.comp (2 * w), ?_⟩
  intro x
  refine ⟨cost x, execution x, ?_⟩
  have hw : w.eval (EncodingSize.rational x) = weight (shift x) := by
    simp only [w, eval_add, eval_X, eval_C, eval_ofNat, shift, weight]
  rw [cost, eval_add, WordPolynomial.limit_eval, eval_comp, eval_mul, eval_ofNat, hw]
  apply Nat.add_le_add (FractionValue.bound _)
  rw [← EndpointFloor.eval_bound]
  exact evalMono _ (VertexLength.reduced_size _)

end FlatnessBits.ClosestInteger
