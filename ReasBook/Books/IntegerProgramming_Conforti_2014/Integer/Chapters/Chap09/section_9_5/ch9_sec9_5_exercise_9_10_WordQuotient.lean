/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_EndpointSize

/-! Quotients for one-dimensional projection endpoints. Swap the two
loaded words of the divisor before multiplication. The charged subcalls
load the four integers and compute both products. Decoding and normalization
are outside their count. -/

namespace FlatnessBits.WordQuotient
open FractionExpr

def width (x y : ℚ) : ℕ := weight (.mul (.lit x) (.lit y))

def cost (x y : ℚ) : ℕ := FractionEval.charge (width x y) (.mul (.lit x) (.lit y))

def run (x y : ℚ) : Option (ℚ × ℕ) := do
  let p ← FractionEval.eval (width x y) (.lit x)
  let (a,b,s) ← FractionEval.eval (width x y) (.lit y)
  let (u,v,t) ← FractionOps.mulPair p (b,a,s)
  return (Rat.divInt (Binary.decode u) (Binary.decode v), t)

theorem execution (x y : ℚ) : run x y = some (x / y, cost x y) := by
  have hx : weight (.lit x) ≤ width x y := by unfold width; simp only [weight]; omega
  have hy : weight (.lit y) ≤ width x y := by unfold width; simp only [weight]; omega
  obtain ⟨hnx,hdx⟩ := fits (.lit x)
  obtain ⟨hny,hdy⟩ := fits (.lit y)
  simp only [num,den] at hnx hdx hny hdy
  have hu : EncodingSize.integer (x.num * y.den) ≤ width x y := by
    apply (RestoreSize.integer_mul _ _).trans
    unfold width
    rw [weight]
    omega
  have hv : EncodingSize.integer (x.den * y.num) ≤ width x y := by
    apply (RestoreSize.integer_mul _ _).trans
    unfold width
    rw [weight]
    omega
  have hq : Rat.divInt (x.num * y.den) (x.den * y.num) = x / y := by
    rw [← Rat.divInt_div_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
  simp only [run, FractionEval.execution _ _ hx, FractionEval.execution _ _ hy,
    Option.bind_eq_bind, Option.bind_some, num, den, FractionOps.mul_spec,
    Binary.decode_word _ _ hu, Binary.decode_word _ _ hv, hq]
  rfl

theorem cost_le (x y : ℚ) (k : ℕ) (hx : EncodingSize.rational x ≤ k)
    (hy : EncodingSize.rational y ≤ k) :
    cost x y ≤ FractionCost.limit (2*k+6) := by
  apply (FractionValue.bound (.mul (.lit x) (.lit y))).trans
  apply FractionCost.mono
  simp only [weight]
  omega

theorem bound (x y : ℚ) (k : ℕ) (hx : EncodingSize.rational x ≤ k)
    (hy : EncodingSize.rational y ≤ k) :
    cost x y ≤ 2 * FractionCost.limit (2*k+6) := by
  have := cost_le x y k hx hy
  omega

theorem size (x y : ℚ) (k : ℕ) (hx : EncodingSize.rational x ≤ k)
    (hy : EncodingSize.rational y ≤ k) :
    EncodingSize.rational (x / y) ≤ 4*k+3 := by
  have := Endpoints.rational_div x y
  omega

end FlatnessBits.WordQuotient
