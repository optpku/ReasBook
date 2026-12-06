/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Definition 16.17.1: unique factorization domains

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 469.


See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 469.




Translation bridges: "associate" is `Associated` (`b * u = a` for a unit `u`), "irreducible" is
`Irreducible`, "unit" is `IsUnit`, "unique up to associates and order" is `Multiset.Rel Associated`
(equal length together with a matching up-to-associates reordering), and "UFD" as an ambient,
inferable property of the carrier is mathlib's class `UniqueFactorizationMonoid α`, a `Prop`-class
on `CommMonoidWithZero α`. Shoup's "throughout this section `D` denotes an integral domain" is
supplied ambiently as `[CommRing α] [IsDomain α]` (equivalently `[IsDomain α]` plus the carrier
instances); the owner class itself needs only `[CommMonoidWithZero α]`, and the constructing
direction additionally needs cancellation `[IsCancelMulZero α]`, which holds
automatically for an integral domain.

The definition is recorded as canonical checks: the main labeled entry checks mathlib's
`UniqueFactorizationMonoid`, clause (i) checks `WfDvdMonoid.exists_factors`, clause (ii) checks
`UniqueFactorizationMonoid.factors_unique`, and the characterizing `iff` direction checks
`UniqueFactorizationMonoid.of_existsUnique_irreducible_factors` specialized to the integral-domain
carrier with cancellation inferred from `[IsDomain R]`. The standard examples `ℤ` and `F[X]` are
canonical instances reused by `example`. The source's own remark that one may (or may not) single
out a distinguished representative among associate irreducibles is *not* encoded as a choice here,
precisely because in general no canonical choice exists; mathlib's `Associates.unique'` records
uniqueness without committing to a representative and is reused directly by `#check`.
-/

universe u

/- Definition 16.17.1 -/
#check (UniqueFactorizationMonoid :
  (α : Type u) → [CommMonoidWithZero α] → Prop)

/- Definition 16.17.1 (1) -/
#check (WfDvdMonoid.exists_factors :
  ∀ {α : Type u} [CommMonoidWithZero α] [WfDvdMonoid α] (a : α), a ≠ 0 →
    ∃ f : Multiset α, (∀ b ∈ f, Irreducible b) ∧ Associated f.prod a)

/- Definition 16.17.1 (2) -/
#check (UniqueFactorizationMonoid.factors_unique :
  ∀ {α : Type u} [CommMonoidWithZero α] [UniqueFactorizationMonoid α]
    {f g : Multiset α}, (∀ x ∈ f, Irreducible x) → (∀ x ∈ g, Irreducible x) →
      Associated f.prod g.prod → Multiset.Rel Associated f g)

/- Definition 16.17.1 (3) -/
#check (UniqueFactorizationMonoid.of_existsUnique_irreducible_factors :
  ∀ {R : Type u} [CommRing R] [IsDomain R]
    (_eif : ∀ a : R, a ≠ 0 →
      ∃ f : Multiset R, (∀ b ∈ f, Irreducible b) ∧ Associated f.prod a)
    (_uif : ∀ f g : Multiset R, (∀ x ∈ f, Irreducible x) → (∀ x ∈ g, Irreducible x) →
      Associated f.prod g.prod → Multiset.Rel Associated f g),
    UniqueFactorizationMonoid R)

/- Definition 16.17.1 (distinguished representative remark) -/
#check (Associates.unique' :
  ∀ {α : Type u} [CommMonoidWithZero α] [UniqueFactorizationMonoid α]
    {p q : Multiset (Associates α)},
    (∀ a ∈ p, Irreducible a) → (∀ a ∈ q, Irreducible a) → p.prod = q.prod → p = q)

-- The source's examples: `ℤ` and `F[X]` are unique factorization domains.
example : UniqueFactorizationMonoid ℤ := inferInstance

example (F : Type u) [Field F] : UniqueFactorizationMonoid (Polynomial F) := inferInstance
