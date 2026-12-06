/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Theorem 16.17.12: unique factorization in `D[X]`

Source (Shoup, Theorem 16.17.12, whose body calls it Theorem 16.44): if `D` is a UFD, every
non-zero, non-unit element of `D[X]` can be expressed as a product of irreducibles in `D[X]`.

Mathlib already knows that `D[X]` is a unique factorization monoid whenever `D` is
(`Polynomial.uniqueFactorizationMonoid`), and every non-zero element of a UFD admits an irreducible
multiset factorization (`UniqueFactorizationMonoid.exists_factors`). The source-facing theorem
below specializes this to polynomials with the source's explicit nonzero and nonunit hypotheses.
-/

public section UniqueFactorizationMonoid

open Polynomial

variable {D : Type u} [CommRing D] [UniqueFactorizationMonoid D]

/-- Theorem 16.17.12: if `D` is a UFD, every non-zero, non-unit polynomial `f` in `D[X]` is the
product of a multiset of irreducible polynomials. Here `p.prod` is the product of the multiset
`p`, and each member of `p` is irreducible in `D[X]`. -/
theorem exists_irreducible_factorization_of_polynomial (f : D[X]) (hf0 : f ≠ 0)
    (hfu : ¬ IsUnit f) :
    ∃ p : Multiset D[X], (∀ q ∈ p, Irreducible q) ∧ p.prod = f :=
  by
    obtain ⟨p, hp, he, _⟩ := (WfDvdMonoid.not_unit_iff_exists_factors_eq f hf0).mp hfu
    exact ⟨p, hp, he⟩

/-- Theorem 16.17.12 (1): up-to-unit form of the irreducible factorization of a non-zero
polynomial over a UFD, matching the shape of mathlib's `exists_factors` factorization theorem
(`Associated p.prod f` means `p.prod` and `f` differ by a unit of `D[X]`). -/
theorem exists_irreducible_factorization_of_polynomial_associated (f : D[X]) (hf0 : f ≠ 0) :
    ∃ p : Multiset D[X], (∀ q ∈ p, Irreducible q) ∧ Associated p.prod f :=
  WfDvdMonoid.exists_factors f hf0

-- Canonical owners reused by the source-facing bridge above (no new declaration).
#check @Polynomial.uniqueFactorizationMonoid
#check @WfDvdMonoid.exists_factors

end UniqueFactorizationMonoid
