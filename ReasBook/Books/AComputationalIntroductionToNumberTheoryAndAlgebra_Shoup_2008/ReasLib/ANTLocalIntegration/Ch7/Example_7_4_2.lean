/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Example 7.4.2: a cubic, its factorisation, and its roots

Shoup, §7.2.3 "Polynomial evaluation" (printed Example 7.30): the polynomial
`g = 2X³ - 2X² + X - 1 ∈ ℤ[X]` factors as `g = (2X² + 1)(X - 1)`, satisfies
`g(α) = (2α² + 1)(α - 1)` for every `α` in `ℤ` or in an extension ring of `ℤ`, has the unique
integer root `1`, has no other real root, and has the additional complex roots `±i/√2`.

The concrete polynomial is the definition `Ch7.example_7_4_2_g`. The evaluation law uses
`Polynomial.aeval` for an arbitrary `ℤ`-algebra, the faithful formal counterpart of "an
extension ring of `ℤ`", and the root clauses use mathlib's canonical `Polynomial.IsRoot`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

open Polynomial

/-- Example 7.4.2. The source polynomial `g = 2X³ - 2X² + X - 1 ∈ ℤ[X]`. -/
noncomputable def example_7_4_2_g : Polynomial ℤ :=
  Polynomial.C 2 * Polynomial.X ^ 3 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X -
    Polynomial.C 1

/-- Example 7.4.2. The factorisation `g = (2X² + 1)(X - 1)` in `ℤ[X]`. -/
theorem example_7_4_2_factorization :
    example_7_4_2_g =
      (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) :=
  sorry

/-- Example 7.4.2. For any element `α` of a ring `A` with a `ℤ`-algebra structure (in particular,
`A = ℤ` or an extension ring of `ℤ`), the evaluation identity
`g(α) = (2α² + 1)(α - 1)` holds, where `g(α) = Polynomial.aeval α example_7_4_2_g`. -/
theorem example_7_4_2_eval {A : Type u} [CommRing A] [Algebra ℤ A] (α : A) :
    Polynomial.aeval α example_7_4_2_g = (algebraMap ℤ A 2 * α ^ 2 + 1) * (α - 1) :=
  sorry

/-- Example 7.4.2. In `ℤ`, the polynomial `g` has the root `1` and no other root. -/
theorem example_7_4_2_roots_int (x : ℤ) :
    example_7_4_2_g.IsRoot x ↔ x = 1 :=
  sorry

/-- Example 7.4.2. In `ℝ`, the polynomial `g` has the root `1` and no other root. -/
theorem example_7_4_2_roots_real (x : ℝ) :
    (example_7_4_2_g.map (Int.castRingHom ℝ)).IsRoot x ↔ x = 1 :=
  sorry

/-- Example 7.4.2. In `ℂ`, the roots of `g` are exactly `1`, `i/√2`, and `-i/√2`. -/
theorem example_7_4_2_roots_complex (x : ℂ) :
    (example_7_4_2_g.map (Int.castRingHom ℂ)).IsRoot x ↔
      x = 1 ∨ x = Complex.I / (Real.sqrt 2 : ℂ) ∨ x = -Complex.I / (Real.sqrt 2 : ℂ) :=
  sorry

end Ch7

end
