/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LengthTape
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoxExponent
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PowerWord

/-! From a system tape to the radius for the witness box in Exercise 9.10.
The caller supplies the dimension from the decoded header. Count the
length scan, unary conversion, exponent arithmetic and power emission. -/
namespace FlatnessBits.BoxRadius
open BranchSearch Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def length (xs : Bits) : Option (ℕ × ℕ) := do
  let (marks, t) ← LengthTape.marks xs
  let (s, u) ← UnaryValue.run marks
  return (s, t + u)

theorem length_spec :
    let s := rational_linear_system_encoding_size A b
    ∃ t, length (system A b) = some (s, t) ∧ t ≤ 14 * (n + s) + 7 := by
  intro s
  obtain ⟨u, hu, bu⟩ := UnaryValue.linear s
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hx : (system A b).length ≤ 5 * s + 2 * n.size + 2 := (size_bounds A b).2
  refine ⟨(system A b).length + s + 2 + u, ?_, by omega⟩
  unfold s at *
  simp only [length, LengthTape.measured, Option.bind_eq_bind, Option.bind_some, hu, Option.pure_def]

def exponent (n : ℕ) (xs : Bits) : Option (ℕ × ℕ) := do
  let (s, t) ← length xs
  let (k, u) ← BoxExponent.run n s
  return (k, t + u)

theorem exponent_bound : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ t, exponent n (system U v) = some (BoxReduction.exponent U v, t) ∧
      t ≤ p.eval (n + rational_linear_system_encoding_size U v) := by
  obtain ⟨p, hp⟩ := BoxExponent.certified
  refine ⟨14 * X + 7 + p, ?_⟩
  intro a k U v
  obtain ⟨t, ht, bt⟩ := length_spec U v
  obtain ⟨u, hu, bu⟩ := hp k (rational_linear_system_encoding_size U v)
  refine ⟨t + u, ?_, ?_⟩
  · simp only [exponent, ht, Option.bind_eq_bind, Option.bind_some, hu, Option.pure_def,
      BoxReduction.exponent]
  · simp only [eval_add, eval_mul, eval_X, eval_ofNat]
    exact Nat.add_le_add bt bu

def run (n : ℕ) (xs : Bits) : Option (ℤ × ℕ) := do
  let (k, t) ← exponent n xs
  let (r, u) ← PowerWord.run k
  return (r, t + u)

theorem uniform : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ t, run n (system U v) = some (BoxReduction.radius U v, t) ∧
      t ≤ p.eval (n + rational_linear_system_encoding_size U v) := by
  obtain ⟨p, hp⟩ := exponent_bound
  refine ⟨p + (20 * (C Explicit.coefficient * (X + 1) ^ 17) + 12), ?_⟩
  intro a k U v
  obtain ⟨t, ht, bt⟩ := hp U v
  obtain ⟨u, hu, bu⟩ := PowerWord.linear (BoxReduction.exponent U v)
  refine ⟨t + u, ?_, ?_⟩
  · rw [run, ht]
    simp only [Option.bind_eq_bind, Option.bind_some, hu, Option.pure_def, BoxReduction.radius]
  · simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat, eval_one]
    exact Nat.add_le_add bt (bu.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Explicit.majorant k _)) _))

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ t, run n (system U v) = some (BoxReduction.radius U v, t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p, hp⟩ := uniform
  refine ⟨p.comp (C n + X), ?_⟩
  intro a U v
  rw [eval_comp, eval_add, eval_C, eval_X]
  exact hp U v

end FlatnessBits.BoxRadius
