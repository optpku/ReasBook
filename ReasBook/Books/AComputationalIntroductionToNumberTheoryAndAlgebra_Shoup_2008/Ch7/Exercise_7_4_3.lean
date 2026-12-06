/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.RootMultiplicity

/-!
# Exercise 7.4.3: multiplicity decomposition at a root

Shoup, §7.2.3 "Polynomial evaluation", Exercise 7.19 (printed under this item's label
`Exercise 7.4.3`; the source prose numbers it `EXERCISE 7.18`). Let `R` be a commutative ring,
`g ∈ R[X]` with `deg(g) = k ≥ 0` and `x ∈ R`.

* (a) There are `m` with `0 ≤ m ≤ k` and `q ∈ R[X]` with `g = (X - x)^m · q` and `q(x) ≠ 0`;
  moreover `m` and `q` are uniquely determined.
* (b) Writing `g(X + x) = ∑_{i=0}^{k} bᵢ Xⁱ`, one has `b₀ = ⋯ = b_{m-1} = 0` and
  `b_m = q(x) ≠ 0`.

The canonical owner of `m` is mathlib's `Polynomial.rootMultiplicity x g` (the largest power of
`X - C x` dividing `g`) and the canonical `q` is the quotient `g /ₘ (X - C x) ^ m`; the shift
`g(X + x)` is `Polynomial.comp` with `X + C x`, and the `bᵢ` are `Polynomial.coeff`. Since the
shift has degree `k`, coefficient vanishing below `m` forces `bᵢ = 0` for every `i < m`, and the
sum display is encoded through `coeff` without an explicit degree cutoff.

The textbook rings here are the coefficient rings of Shoup's book, which are commutative; the
hypothesis `[CommRing R]` is the ambient setting of mathlib's `rootMultiplicity`. The hypothesis
`g ≠ 0` is the nonvacuity implicit in the source: for `g = 0` the condition `q(x) ≠ 0` cannot be
met by the factorisation. No integrality, domain, or nonzero hypotheses on `x` are added.

The reusable declarations live in `Polynomial`; this file records the source entry as typed
checks against that public API.
-/

universe u

namespace Ch7

end Ch7

open Polynomial

/- Exercise 7.4.3 -/
#check (Polynomial.rootMultiplicity_decomposition :
  ∀ {R : Type u} [CommRing R] {g : R[X]} (_ : g ≠ 0) {k : ℕ} (_ : g.natDegree = k) (x : R),
    (∃ m : ℕ, m ≤ k ∧ ∃ q : R[X], g = (X - C x) ^ m * q ∧ q.eval x ≠ 0) ∧
      (∀ m : ℕ, ∀ q : R[X], g = (X - C x) ^ m * q → q.eval x ≠ 0 →
        m = g.rootMultiplicity x ∧ q = g /ₘ (X - C x) ^ g.rootMultiplicity x))

/- Exercise 7.4.3 (1) -/
#check (Polynomial.rootMultiplicity_eq_of_eq_pow_mul :
  ∀ {R : Type u} [CommRing R] {g : R[X]} (_ : g ≠ 0) {m : ℕ} {x : R} {q : R[X]}
    (_ : g = (X - C x) ^ m * q) (_ : q.eval x ≠ 0), m = g.rootMultiplicity x)

/- Exercise 7.4.3 (2) -/
#check (Polynomial.divByMonic_pow_rootMultiplicity_eq_of_eq_pow_mul :
  ∀ {R : Type u} [CommRing R] {g : R[X]} (_ : g ≠ 0) {k : ℕ} (_ : g.natDegree = k)
    {x : R} {m : ℕ} {q : R[X]} (_ : g = (X - C x) ^ m * q) (_ : q.eval x ≠ 0),
    m = g.rootMultiplicity x ∧ q = g /ₘ (X - C x) ^ g.rootMultiplicity x)

/- Exercise 7.4.3 (3) -/
#check (Polynomial.coeff_comp_add_zero_of_rootMultiplicity :
  ∀ {R : Type u} [CommRing R] {g : R[X]} (_ : g ≠ 0) {k : ℕ} (_ : g.natDegree = k) (x : R),
    (∀ i : ℕ, i < g.rootMultiplicity x → (g.comp (X + C x)).coeff i = 0) ∧
      (g.comp (X + C x)).coeff (g.rootMultiplicity x) =
        (g /ₘ (X - C x) ^ g.rootMultiplicity x).eval x ∧
      (g.comp (X + C x)).coeff (g.rootMultiplicity x) ≠ 0)
