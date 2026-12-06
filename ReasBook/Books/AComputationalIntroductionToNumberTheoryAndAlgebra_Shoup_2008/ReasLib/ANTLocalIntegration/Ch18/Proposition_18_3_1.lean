/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Proposition 18.3.1 (Shoup, §18.3): the Algorithm MP loop invariant `g ∣ φ` and `deg g ≤ M`

Setup (source §18.3, Algorithm MP). Let `Ψ = {αᵢ}` be a linearly generated sequence over a
field `F` with minimal polynomial `φ ∈ F[X]`, and let `M > 0` be an upper bound on the degree
`m = deg(φ)`. In the main loop, `π` ranges over the dual space `D_F(V)` (so `π : V →ₗ[F] F`),
`Ψ_π` is the projected sequence `i ↦ π(αᵢ)`, and `φ_π` denotes the minimal polynomial of
`Ψ_π`. Since every `φ_π` divides every generating polynomial of `Ψ_π` and `φ` is a generating
polynomial for `Ψ_π` (indeed `g ⋆ Ψ_π = π(g ⋆ Ψ)`), each `φ_π` divides `φ`. Starting from
`g = 1` and updating `g ← lcm(g, φ_π)` each iteration, the loop invariant is:

* `g` is the least common multiple of a number of divisors of `φ`, hence `g ∣ φ`;
* consequently `deg(g) ≤ M`.

Formalization. The loop's `g` is the concrete term `Finset.univ.lcm f` for the finite family
`f : ι → F[X]` of so-far-adopted projected minimal polynomials `φ_π`, each satisfying
`f i ∣ φ`. The source's two claims are stated atomically: the divisibility `g ∣ φ` (clause
(1)) and the degree bound `deg(g) ≤ M` (clause (2)). These are exactly mathlib's
`Finset.lcm_dvd` (lcm of divisors divides `φ`) composed with
`Polynomial.natDegree_le_of_dvd` (a divisor of a non-zero polynomial has degree at most
`φ.natDegree ≤ M`); these canonical facts are recorded in the trailing `#check` block. The
projected-sequence machinery `π`, `Ψ_π`, `φ_π` is not unfolded as a carrier: the source's own
argument only ever uses the resulting divisibility `φ_π ∣ φ`, which is kept as the explicit
hypothesis `h`.
-/

public section

open Polynomial Finset

universe u v

/-- **Proposition 18.3.1 (1)** (Shoup, §18.3, Algorithm MP loop invariant). Let `Ψ` be a
linearly generated sequence over a field `F` with minimal polynomial `φ ∈ F[X]`, and let
`f : ι → F[X]` be the finite family of minimal polynomials `φ_π` of the projected sequences
`Ψ_π` adopted in the first iterations of the main loop. Each `φ_π` divides `φ`
(`h : ∀ i, f i ∣ φ`), because `φ` is a generating polynomial for `Ψ_π` and `φ_π` divides every
generating polynomial of `Ψ_π`. Hence the running value `g = Finset.univ.lcm f`, the least
common multiple of these divisors, is itself a divisor of `φ`: `g ∣ φ`. -/
theorem lcm_dvd_minimalPolynomial {ι : Type u} {K : Type v} [Field K] [DecidableEq K]
    [Fintype ι] {φ : K[X]} (f : ι → K[X]) (h : ∀ i : ι, f i ∣ φ) :
    (Finset.univ.lcm f) ∣ φ :=
  sorry

/-- **Proposition 18.3.1 (2)** (Shoup, §18.3, Algorithm MP loop invariant). With the setup of
clause (1), if moreover `φ ≠ 0` and `M : ℕ` is the assumed upper bound on the degree of the
minimal polynomial, `φ.natDegree ≤ M`, then the running value `g = Finset.univ.lcm f`
satisfies `deg(g) ≤ M`, i.e. `g.natDegree ≤ M`. -/
theorem natDegree_lcm_le {ι : Type u} {K : Type v} [Field K] [DecidableEq K] [Fintype ι]
    {φ : K[X]} (f : ι → K[X]) {M : ℕ}
    (h : ∀ i : ι, f i ∣ φ) (hφ0 : φ ≠ 0) (hM : φ.natDegree ≤ M) :
    (Finset.univ.lcm f).natDegree ≤ M :=
  sorry

end

-- Canonical-reuse block: mathlib owns the lcm-of-divisors and degree-of-divisor facts.
#check Finset.lcm_dvd
#check Finset.dvd_lcm
#check Polynomial.natDegree_le_of_dvd
