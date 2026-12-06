/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Proposition 7.4.1: at most `k` distinct roots in an integral domain

Shoup, §7.2.3 "Polynomial evaluation" (source Theorem 7.14):

> Let `D` be an integral domain, and suppose that `g ∈ D[X]`, with `deg(g) = k ≥ 0`. Then `g` has
> at most `k` distinct roots.

This is recorded as an immediate consequence of the product-divisibility theorem
(`Ch7.theorem_7_4_5_prod_dvd_of_roots`, source Theorem 7.13). A family of distinct roots is encoded
as a `Finset D`, so distinctness is automatic.

The bound through `natDegree` assumes `g ≠ 0`. In the literal source form, the hypothesis `hdeg : g.degree = (k : WithBot ℕ)` for `k : ℕ` already
implies `g ≠ 0` and hence `natDegree g = k`. The canonical mathlib owner
`Polynomial.ncard_rootSet_le` (root set in an
integral-domain algebra) is reached through a bridge companion.

-/

public section

universe u

namespace Ch7

/-- Proposition 7.4.1 (1): if every element of a finite set `s` in an integral domain
`D` is a root of a nonzero polynomial `g : D[X]`, then `s` has at most `g.natDegree` elements. -/
theorem prop_7_4_1_card_roots_le_natDegree {D : Type u} [CommRing D] [IsDomain D]
    (g : Polynomial D) (hg : g ≠ 0) (s : Finset D) (h : ∀ x ∈ s, g.IsRoot x) :
    s.card ≤ g.natDegree :=
  Polynomial.card_le_degree_of_subset_roots fun x hx => (Polynomial.mem_roots hg).mpr (h x hx)

/-- Proposition 7.4.1 (2): a polynomial `g : D[X]` over an integral domain `D` with `g.degree = k`
for a natural number
`k` has at most `k` distinct roots. The degree equation already forces `g ≠ 0`. -/
theorem prop_7_4_1_card_roots_le_degree {D : Type u} [CommRing D] [IsDomain D]
    (g : Polynomial D) (k : ℕ) (hdeg : g.degree = (k : WithBot ℕ))
    (s : Finset D) (h : ∀ x ∈ s, g.IsRoot x) :
    s.card ≤ k := by
  have hg : g ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  simpa only [Polynomial.natDegree_eq_of_degree_eq_some hdeg] using
    prop_7_4_1_card_roots_le_natDegree g hg s h

/-- Bridge to the canonical root-set bound: the root set of `g` inside its coefficient ring `D`
has at most `g.natDegree` elements. -/
theorem prop_7_4_1_ncard_rootSet_le {D : Type u} [CommRing D] [IsDomain D] (g : Polynomial D) :
    Set.ncard (g.rootSet D) ≤ g.natDegree :=
  Polynomial.ncard_rootSet_le g D

end Ch7
