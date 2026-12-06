/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# Exercise 16.11.4

"A computational introduction to number theory and algebra", §16.7 (*Formal derivatives*):

> Let `g ∈ R[X]` with `deg g = k ≥ 0`, and let `x ∈ R`. Show that if we evaluate `g` at `X + x`,
> writing `g(X + x) = ∑_{i = 0}^{k} bᵢ Xⁱ` with `b₀, …, bₖ ∈ R`, then
> `i! · bᵢ = (Dⁱ g)(x)` for `i = 0, …, k`.

The shift `g(X + x)` is mathlib's Taylor expansion `Polynomial.taylor x g`, the iterated formal
derivative `Dⁱ g` is `Polynomial.derivative^[i] g`, and `deg g = k` is recorded as
`g.degree = (k : WithBot ℕ)` (the source's condition `k ≥ 0` is automatic since `k : ℕ`). The
coefficients `b₀, …, bₖ` are represented by a function `b : ℕ → R` pinned by the expansion
hypothesis.

The coefficient identity `i! * (taylor x g).coeff i = (Dⁱ g)(x)` combines `Polynomial.taylor_coeff`
with the Hasse-derivative/iterated-derivative bridge `factorial_smul_hasseDeriv`; the
unbounded companion below records it without the degree bound, the coefficient bridge identifies
the source's displayed `bᵢ`, and the main entry states the source's range `i ≤ k`.
-/

@[expose] public section

open Finset

namespace Polynomial

/-- The coefficient bridge for Exercise 16.11.4: for every `i`, factorial `i` multiplied by the
`i`-th coefficient of the Taylor expansion `taylor x g` is the value of the iterated formal
derivative `Dⁱ g` at `x`, i.e. `i! * (taylor x g).coeff i = (Dⁱ g)(x)` in the ring `R`. -/
theorem factorial_mul_taylor_coeff_eq_iterate_derivative_eval {R : Type u} [CommRing R]
    (g : R[X]) (x : R) (i : ℕ) :
    i.factorial * (taylor x g).coeff i = (derivative^[i] g).eval x := sorry

/-- The degree-bound coefficient bridge for Exercise 16.11.4: if `g.degree = k` and
`g(X + x) = ∑_{i ≤ k} bᵢ Xⁱ`, then for `i ≤ k` the displayed coefficient `bᵢ` is the `i`-th
Taylor coefficient of `g` at `x`, i.e. `bᵢ = (taylor x g).coeff i`. -/
theorem taylor_coeff_eq_of_deg_eq_and_sum_range {R : Type u} [CommRing R] (g : R[X]) (x : R)
    (b : ℕ → R) {k : ℕ} (hg : g.degree = (k : WithBot ℕ))
    (hb : taylor x g = ∑ i ∈ range (k + 1), C (b i) * X ^ i) {i : ℕ} (hi : i ≤ k) :
    b i = (taylor x g).coeff i := sorry

/-- Exercise 16.11.4: if `g.degree = k` with `k ≥ 0` and `g(X + x) = ∑_{i ≤ k} bᵢ Xⁱ`, then for
`i = 0, …, k` we have `i! * bᵢ = (Dⁱ g)(x)`. -/
theorem factorial_mul_coeff_eq_iterate_derivative_eval {R : Type u} [CommRing R]
    (g : R[X]) (x : R) (b : ℕ → R) {k : ℕ} (hg : g.degree = (k : WithBot ℕ))
    (hb : taylor x g = ∑ i ∈ range (k + 1), C (b i) * X ^ i) :
    ∀ i, i ≤ k → i.factorial * b i = (derivative^[i] g).eval x := sorry

end Polynomial
