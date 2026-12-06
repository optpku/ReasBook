/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Square subgroups and the index `[G : G²]`

Reusable foundation for Shoup, Exercise 6.16 (carried under this item's label `Exercise 6.3.2`,
§6.3 Cosets and quotient groups).

The source computes the index `[Zₙ^* : (Zₙ^*)²] = 2ʳ` of the square subgroup of the unit group
`Zₙ^* = (ZMod n)ˣ` for an odd `n` with `r` distinct prime factors. Two abstract facts drive that
computation, independently of `ZMod`:

* `index_square_eq_two_of_even_of_isCyclic`: in a finite cyclic group of even order, squaring is
  `2`-to-`1`, so the square subgroup has index `2`. This is the per-factor phenomenon for each odd
  prime-power unit group `(ZMod pᵢ^{eᵢ})ˣ`.
* `index_square_prod`: the index of the square subgroup is multiplicative over direct products,
  giving the exponent `2ʳ` from the `r` prime-power factors.

The canonical owners are mathlib's `Subgroup.square` (`{s | IsSquare s}`), `Subgroup.index`
(`Nat.card (G ⧸ H)`), `Subgroup.index_prod`, and `IsCyclic`.
-/

public section

universe u

namespace Ch6

/-- Abstract per-factor core of Exercise 6.3.2: in a finite cyclic group `F` of even order, the
square subgroup `F² = Subgroup.square F` has index `2`, i.e. `[F : F²] = 2`. Squaring on a finite
even-order cyclic group is a `2`-to-`1` map with image exactly `F²`, so the kernel has two elements
and the index is `|F| / |F²| = 2`. -/
theorem index_square_eq_two_of_even_of_isCyclic {F : Type u} [CommGroup F] [Fintype F]
    (hcyc : IsCyclic F) (heven : Even (Nat.card F)) :
    (Subgroup.square F).index = 2 :=
  sorry

/-- Squaring is bijective in a finite abelian group of odd order. -/
theorem index_square_eq_one_of_odd {F : Type u} [CommGroup F] [Fintype F]
    (hodd : Odd (Nat.card F)) : (Subgroup.square F).index = 1 :=
  sorry

/-- Index multiplicativity of Exercise 6.3.2: the index of the square subgroup of a direct product
`G × G'` is the product of the indices of the square subgroups, so a product of `r` even-order
factors contributes the exponent `2ʳ`. Stated with mathlib's `Subgroup.index_prod`. -/
theorem index_square_prod {G : Type u} {G' : Type*} [CommGroup G] [CommGroup G'] :
    (Subgroup.square (G × G')).index = (Subgroup.square G).index * (Subgroup.square G').index :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by the square-index foundation: the square subgroup, the index
-- of a subgroup, index multiplicativity, and cyclicity of odd prime-power unit groups.
#check @Subgroup.square
#check @Subgroup.mem_square
#check @Subgroup.index
#check @Subgroup.index_eq_card
#check @Subgroup.index_prod
#check @IsSquare
#check @IsCyclic
#check @ZMod.isCyclic_units_of_prime_pow
#check Ch6.index_square_eq_two_of_even_of_isCyclic
#check Ch6.index_square_prod
