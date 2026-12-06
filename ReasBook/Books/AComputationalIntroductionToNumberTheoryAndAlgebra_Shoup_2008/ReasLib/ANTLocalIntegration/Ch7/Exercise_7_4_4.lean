/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exercise 7.4.4: root multiplicities are bounded by the degree

Shoup, §7.2.3 "Polynomial rings" (printed in the source as Exercise 7.19, under this item's
label `Exercise 7.4.4`): if `D` is an integral domain and `g ∈ D[X]` has `deg(g) = k ≥ 0`, then

`∑_{x ∈ D} mₓ(g) ≤ k`,

where `mₓ(g)` is the multiplicity of `x` as a root of `g` (Exercise 7.18), with `mₓ(0) := ∞` for
completeness. This refines the distinct-root bound of Theorem 7.4.6 by weighting each root with
its multiplicity.

The source notion `mₓ(g)` is already owned by mathlib's `Polynomial.rootMultiplicity x g`, and the
finite root-multiplicity multiset is `Polynomial.roots`. Non-roots contribute `0`
(`Polynomial.rootMultiplicity_eq_zero`), so the sum over all `x ∈ D` is faithfully encoded as a
finite sum over the distinct roots `g.roots.toFinset`; the bound is `Polynomial.card_roots'`,
which specializes to `g.natDegree`. All theorem bodies are `:= sorry`: this is the statement
stage.
-/

public section

universe u

open Polynomial Finset

namespace Ch7

/-- Exercise 7.4.4 (source Exercise 7.19). Let `D` be an integral domain and `g ∈ D[X]`. Then the
sum of the root multiplicities of `g` over the distinct roots of `g` is at most `deg(g)`:

`∑_{x ∈ g.roots.toFinset} mₓ(g) ≤ g.natDegree`,

where `mₓ(g) = Polynomial.rootMultiplicity x g`. Non-roots contribute `0`, so this is the source's
sum over all `x ∈ D`. -/
theorem exercise_7_4_4_sum_rootMultiplicity_le {D : Type u} [CommRing D] [IsDomain D]
    [DecidableEq D] (g : Polynomial D) (hg : g ≠ 0) :
    (∑ x ∈ g.roots.toFinset, rootMultiplicity x g) ≤ g.natDegree :=
  sorry

/-- Exercise 7.4.4 (source Exercise 7.19), in the source's `deg(g) = k ≥ 0` form: if
`g.natDegree = k`, then the multiplicity-weighted sum over the roots of `g` is at most `k`. -/
theorem exercise_7_4_4_sum_rootMultiplicity_le_natDegree_eq {D : Type u} [CommRing D] [IsDomain D]
    [DecidableEq D] {g : Polynomial D} {k : ℕ} (hg : g ≠ 0) (hdeg : g.natDegree = k) :
    (∑ x ∈ g.roots.toFinset, rootMultiplicity x g) ≤ k :=
  sorry

-- The weighted bound is the multiset-cardinality bound for `g.roots`; the number of distinct
-- roots is only a lower bound on this multiplicity-weighted sum.
#check @Polynomial.card_roots'
#check @Polynomial.count_roots

end Ch7

end
