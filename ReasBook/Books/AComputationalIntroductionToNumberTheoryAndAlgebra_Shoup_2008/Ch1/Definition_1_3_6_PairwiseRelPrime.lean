/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Logic.Pairwise

/-!
# Pairwise relatively prime families of integers

This foundation module owns the family-level notion behind Definition 1.3.6: a family
`{aᵢ}` of integers is *pairwise relatively prime* when every two distinct members are relatively
prime. The canonical mathlib spelling is `Pairwise (IsRelPrime.onFun a)`, i.e. the property that
`IsRelPrime (a i) (a j)` holds for all `i ≠ j`. The predicate `Int.IsPairwiseRelPrime` packages that
spelling and the gcd-clause companion `Int.isPairwiseRelPrime_iff_gcd_eq_one` recovers the source's
literal condition `gcd(aᵢ, aⱼ) = 1`.
-/

public section

universe u

namespace Int

/-- A family `a : ι → ℤ` is pairwise relatively prime when every two distinct members `a i` and
`a j` (with `i ≠ j`) are relatively prime, rendered by the canonical `IsRelPrime`. This is the
family-level owner of Definition 1.3.6. -/
def IsPairwiseRelPrime {ι : Type u} (a : ι → ℤ) : Prop :=
  Pairwise (IsRelPrime.onFun a)

/-- Unfolding specification of `Int.IsPairwiseRelPrime`: a family is pairwise relatively prime
exactly when `IsRelPrime (a i) (a j)` holds for all distinct indices `i ≠ j`. -/
theorem isPairwiseRelPrime_iff_forall_relPrime {ι : Type u} (a : ι → ℤ) :
    IsPairwiseRelPrime a ↔ ∀ ⦃i j : ι⦄, i ≠ j → IsRelPrime (a i) (a j) := sorry

/-- Source-faithful gcd-clause bridge for `Int.IsPairwiseRelPrime`: a family of integers is
pairwise relatively prime exactly when `gcd(aᵢ, aⱼ) = 1` for all `i ≠ j`. This packages mathlib's
pointwise anchors `isRelPrime_iff_isCoprime` and `Int.isCoprime_iff_gcd_eq_one` at the
variance-free family level, so downstream items can rewrite the literal condition of
Definition 1.3.6 (`∀ ⦃i j⦄, i ≠ j → ...`) without rebuilding that composition. -/
theorem isPairwiseRelPrime_iff_gcd_eq_one {ι : Type u} (a : ι → ℤ) :
    IsPairwiseRelPrime a ↔ ∀ ⦃i j : ι⦄, i ≠ j → Int.gcd (a i) (a j) = 1 := sorry

/-- Constructor for `Int.IsPairwiseRelPrime` from the pointwise `IsRelPrime` condition. -/
theorem IsPairwiseRelPrime.of_pairwise {ι : Type u} {a : ι → ℤ}
    (h : ∀ ⦃i j : ι⦄, i ≠ j → IsRelPrime (a i) (a j)) : IsPairwiseRelPrime a := sorry

/-- Monotonicity/transport for `Int.IsPairwiseRelPrime`: if a family is pairwise relatively prime
and a second family is pointwise `IsRelPrime` whenever the first is, then the second is pairwise
relatively prime. -/
theorem IsPairwiseRelPrime.mono {ι : Type u} {a b : ι → ℤ} (h : IsPairwiseRelPrime a)
    (hab : ∀ i j : ι, IsRelPrime (a i) (a j) → IsRelPrime (b i) (b j)) :
    IsPairwiseRelPrime b := sorry

/-- Pairwise coprimality forces gcd one when there are at least two indices. -/
theorem gcd_univ_eq_one_of_isPairwiseRelPrime {ι : Type u} [Fintype ι] {a : ι → ℤ}
    (hcard : 1 < Fintype.card ι) (h : IsPairwiseRelPrime a) :
    (Finset.univ : Finset ι).gcd a = 1 := by sorry

/-- Regression of `Int.IsPairwiseRelPrime` to the finite-family `Set.Pairwise` layer used
throughout mathlib (for example in `Finset.gcd`/`Finset.lcm` lemmas): the property restricts to
any subset `s : Set ι` of the index type. -/
theorem IsPairwiseRelPrime.set_pairwise {ι : Type u} {a : ι → ℤ} (h : IsPairwiseRelPrime a)
    (s : Set ι) : Set.Pairwise s (IsRelPrime.onFun a) := sorry

end Int

end
