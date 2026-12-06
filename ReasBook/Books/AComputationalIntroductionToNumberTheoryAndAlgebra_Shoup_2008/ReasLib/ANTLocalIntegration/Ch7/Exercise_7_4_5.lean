/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exercise 7.4.5: the sum of root multiplicities is bounded by the degree

Shoup, §7.2.3 "Polynomial evaluation", Exercise 7.19 (printed under this item's label
`Exercise 7.4.5`): if `D` is an integral domain and `g ∈ D[X]` has `deg(g) = k ≥ 0`, then

`∑_{x ∈ D} mₓ(g) ≤ k`,

where `mₓ(g)` is the multiplicity of `x` as a root of `g` (Exercise 7.18): the exponent `m` with
`g = (X - x)^m · q` and `q(x) ≠ 0`, with `mₓ(0) := ∞` for completeness. This refines the
degree/root-count bound of Theorem 7.12/7.14 by weighting each root with its multiplicity.

Following the decision ladder, the source notion `mₓ(g)` is already owned by mathlib's
`Polynomial.rootMultiplicity x g` (the largest power of `X - C x` dividing `g`); the degree bound
is `Polynomial.card_roots'`. The labeled entry below is therefore a thin source-faithful bridge: the
multiplicity-weighted sum over the distinct roots `g.roots.toFinset` is bounded by `g.natDegree`.
Non-roots contribute `0` (`Polynomial.rootMultiplicity_eq_zero`), so the root-indexed finite sum is
the faithful encoding of the source's sum over all `x ∈ D` even when `D` is infinite. All theorem
bodies are `:= sorry`: this is the statement stage.

The statement carries `[DecidableEq D]`, the hypothesis under which mathlib computes root counts
(`Polynomial.count_roots`) and under which `g.roots.toFinset` is taken as an explicit `Finset`.
-/

public section

universe u

open Polynomial Finset

namespace Ch7

/-- Exercise 7.4.5. Let `D` be an integral domain and `g ∈ D[X]`. Then the sum of the root
multiplicities of `g`, over the distinct roots `x ∈ D` of `g`, is at most `deg(g)`:

`∑_{x ∈ g.roots.toFinset} mₓ(g) ≤ g.natDegree`,

where `mₓ(g) = Polynomial.rootMultiplicity x g` is the multiplicity of `x` as a root of `g`. The sum
is indexed by the finite set `g.roots.toFinset` of distinct roots; this agrees with the source's sum
over all `x ∈ D` because non-roots contribute `0` (`Polynomial.rootMultiplicity_eq_zero`). -/
theorem exercise_7_4_5_sum_rootMultiplicity_le {D : Type u} [CommRing D] [IsDomain D]
    [DecidableEq D] (g : Polynomial D) (hg : g ≠ 0) :
    (∑ x ∈ g.roots.toFinset, rootMultiplicity x g) ≤ g.natDegree :=
  sorry

end Ch7

end
