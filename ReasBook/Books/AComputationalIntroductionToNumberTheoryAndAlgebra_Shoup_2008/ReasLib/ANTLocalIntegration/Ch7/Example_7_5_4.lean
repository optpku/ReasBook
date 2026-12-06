/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.LinearAlgebra.SModEq.Basic

/-!
# Example 7.5.4: integer polynomials vanishing modulo `n` at `x` form `(X - x, n)`

Shoup, §7.3 Ideals and quotient rings (source Example 7.37):

> Let `n` be a positive integer, and let `x` be any integer. Define
> `I := {g ∈ ℤ[X] : g(x) ≡ 0 (mod n)}`. We claim that `I` is the ideal `(X - x, n)` of `ℤ[X]`.

The concrete ideal `I` is `example_7_5_4_vanishingModIdeal n x`, whose membership predicate is the
source congruence `g.eval (x : ℤ) ≡ 0 [SMOD Ideal.span {(n : ℤ)}]`. The two-generator ideal
`(X - x, n)` is the canonical term `Ideal.span {X - C x, (n : ℤ[X])}`. The main labeled entry is the
ideal equality between them, with membership and explicit-cofactor companions exposing both
descriptions. The definition is stated for all `n : ℕ` (it degenerates harmlessly at `n = 0`).
-/

public section

open Polynomial

namespace Ch7

/-- The set `I := {g ∈ ℤ[X] : g(x) ≡ 0 (mod n)}` of integer polynomials vanishing modulo `n` at
`x`, viewed as the ideal `(X - x, n)` of `ℤ[X]`. -/
noncomputable def example_7_5_4_vanishingModIdeal (n : ℕ) (x : ℤ) : Ideal ℤ[X] :=
  Ideal.span {g : ℤ[X] | g.eval x ≡ 0 [SMOD Ideal.span {(n : ℤ)}]}

/-- Membership in `example_7_5_4_vanishingModIdeal`: `g` lies in `I` exactly when `g(x) ≡ 0`
modulo `n`. -/
theorem example_7_5_4_mem_iff_eval (n : ℕ) (x : ℤ) (g : ℤ[X]) :
    g ∈ example_7_5_4_vanishingModIdeal n x ↔ g.eval x ≡ 0 [SMOD Ideal.span {(n : ℤ)}] :=
  sorry

/-- Explicit-cofactor description of `example_7_5_4_vanishingModIdeal`: `g` lies in `I` exactly
when `g = (X - x) * q + n * q'` for some `q, q' : ℤ[X]`, the set-theoretic form of
`(X - x, n)`. -/
theorem example_7_5_4_mem_iff_explicit (n : ℕ) (x : ℤ) (g : ℤ[X]) :
    g ∈ example_7_5_4_vanishingModIdeal n x ↔
      ∃ q q' : ℤ[X], (X - C x) * q + (n : ℤ[X]) * q' = g :=
  sorry

/-- Span description of `example_7_5_4_vanishingModIdeal`: membership in `I` is membership in the
two-generator ideal `(X - x, n)`. -/
theorem example_7_5_4_mem_iff_span (n : ℕ) (x : ℤ) (g : ℤ[X]) :
    g ∈ example_7_5_4_vanishingModIdeal n x ↔ g ∈ Ideal.span {X - C x, (n : ℤ[X])} :=
  sorry

/-- Example 7.5.4: for `n` a positive integer and `x` any integer, the ideal
`I := {g : ℤ[X] : g(x) ≡ 0 (mod n)}` is the ideal `(X - x, n)` of `ℤ[X]`. -/
theorem example_7_5_4_vanishingModIdeal_eq_span (n : ℕ) (x : ℤ) :
    example_7_5_4_vanishingModIdeal n x = Ideal.span {X - C x, (n : ℤ[X])} :=
  sorry

end Ch7

end
