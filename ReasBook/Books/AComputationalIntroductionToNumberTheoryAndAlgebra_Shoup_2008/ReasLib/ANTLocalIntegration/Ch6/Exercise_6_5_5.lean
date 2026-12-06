/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite generation and cyclicity from a subgroup and its quotient

For an additive abelian group `G` and a subgroup `H`, these statements relate
finite generation and cyclicity of `G` to the corresponding properties of `H`
and the quotient `G ⧸ H`.

The quotient cardinality is written as `Nat.card (G ⧸ H)`, so the coprimality
condition is `Nat.Coprime (Nat.card H) (Nat.card (G ⧸ H))`, which is the source's
`gcd(|H|, |G/H|) = 1` because the argument has the form `(m, n)`.
-/

@[expose] public section

namespace Ch6

open AddSubgroup

universe u

/-- Exercise 6.5.5 (a): Let `H` be a subgroup of an abelian group `G`. If `H`
and `G ⧸ H` are both finitely generated, then `G` is finitely generated. -/
theorem fg_of_fg_subgroup_and_quotient {G : Type u} [AddCommGroup G] (H : AddSubgroup G)
    [AddGroup.FG H] [AddGroup.FG (G ⧸ H)] : AddGroup.FG G := sorry

/-- Exercise 6.5.5 (b): Let `H` be a subgroup of a finite abelian group `G`.
If `gcd(|H|, |G/H|) = 1`, and both `H` and `G ⧸ H` are cyclic, then `G` is
cyclic. The coprimality hypothesis is expressed as
`Nat.Coprime (Nat.card H) (Nat.card (G ⧸ H))`. -/
theorem isAddCyclic_of_coprime_card_subgroup_quotient {G : Type u} [AddCommGroup G]
    [Finite G] (H : AddSubgroup G)
    (hcop : Nat.Coprime (Nat.card H) (Nat.card (G ⧸ H)))
    [IsAddCyclic H] [IsAddCyclic (G ⧸ H)] : IsAddCyclic G := sorry

end Ch6

end
