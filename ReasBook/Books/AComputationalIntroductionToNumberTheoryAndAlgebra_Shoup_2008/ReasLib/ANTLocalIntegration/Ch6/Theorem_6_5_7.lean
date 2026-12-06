/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Theorem 6.5.7: an abelian group of prime order is cyclic

Source: Shoup, Theorem 6.33, §6.5 Cyclic groups (carried under this item's label
`Theorem 6.5.7`): if `G` is an abelian group of prime order, then `G` is cyclic.

Translation: "the order of `G` is prime `p`" is `Nat.card G = p` together with `[Fact p.Prime]`;
"abelian" is the typeclass `[CommGroup G]`; and "`G` is cyclic" is mathlib's canonical predicate
`IsCyclic G`. The labeled theorem `isCyclic_of_commGroup_of_prime_card` keeps exactly the source's
hypotheses. Its proof content — "choose `a ≠ 0_G`, its order `k` divides `p`, so `k = 1` or
`k = p`, and `a ≠ 0_G` forces `k = p`, hence `a` generates `G`" — is exposed by the generator
companions over `Subgroup.zpowers` and `Submonoid.powers`, whose canonical owners already live in
mathlib (`zpowers_eq_top_of_prime_card`, `mem_zpowers_of_prime_card`, `mem_powers_of_prime_card`,
`IsCyclic.exists_generator`).
-/

public section

universe u

namespace Ch6

/-- Theorem 6.5.7: if `G` is an abelian group of prime order, then `G` is cyclic. Formally, for a
`CommGroup G` with `Nat.card G = p` and `p` prime, the predicate `IsCyclic G` holds. This is a thin
source-faithful specialization of mathlib's `isCyclic_of_prime_card`, which needs no commutativity
assumption. -/
theorem isCyclic_of_commGroup_of_prime_card {G : Type u} [CommGroup G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p) : IsCyclic G :=
  _root_.isCyclic_of_prime_card h

/-- Generator form of `Ch6.isCyclic_of_commGroup_of_prime_card`: a prime-order abelian group has
a generator, i.e. an element whose `Subgroup.zpowers` is all of `G`. This is the existential reading
of the source's conclusion "`a` generates `G`", matching `IsCyclic.exists_generator`. -/
theorem exists_generator_of_prime_card {G : Type u} [CommGroup G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p) : ∃ g : G, ∀ x : G, x ∈ Subgroup.zpowers g :=
  by
    letI : IsCyclic G := _root_.isCyclic_of_prime_card h
    exact IsCyclic.exists_generator

/-- Key proof step behind `Ch6.isCyclic_of_commGroup_of_prime_card`: in a prime-order abelian group,
any element `g ≠ 1` generates the whole group, `Subgroup.zpowers g = ⊤`. -/
theorem zpowers_eq_top_of_prime_card {G : Type u} [CommGroup G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p) {g : G} (hg : g ≠ 1) : Subgroup.zpowers g = ⊤ :=
  _root_.zpowers_eq_top_of_prime_card h hg

/-- Element-level form of the generator content: in a prime-order abelian group, every element is an
integer power of any non-identity element `g`. -/
theorem mem_zpowers_of_prime_card {G : Type u} [CommGroup G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p) {g g' : G} (hg : g ≠ 1) : g' ∈ Subgroup.zpowers g :=
  _root_.mem_zpowers_of_prime_card h hg

/-- Nonnegative-power reading of the generator content: in a prime-order abelian group, every
element is a natural power of any non-identity element `g`, i.e. lies in `Submonoid.powers g`. -/
theorem mem_powers_of_prime_card {G : Type u} [CommGroup G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p) {g g' : G} (hg : g ≠ 1) : g' ∈ Submonoid.powers g :=
  _root_.mem_powers_of_prime_card h hg

end Ch6

-- Canonical mathlib owners reused by this item (source: `|G| = p` → `Nat.card G = p`;
-- "cyclic" → `IsCyclic G`; "`a` generates `G`" → `Subgroup.zpowers`/`Submonoid.powers`).
#check @IsCyclic
#check @isCyclic_of_prime_card
#check @zpowers_eq_top_of_prime_card
#check @mem_zpowers_of_prime_card
#check @mem_powers_of_prime_card
#check @powers_eq_top_of_prime_card
#check @isCyclic_of_card_dvd_prime
#check @Ch6.isCyclic_of_commGroup_of_prime_card
#check @Ch6.exists_generator_of_prime_card
