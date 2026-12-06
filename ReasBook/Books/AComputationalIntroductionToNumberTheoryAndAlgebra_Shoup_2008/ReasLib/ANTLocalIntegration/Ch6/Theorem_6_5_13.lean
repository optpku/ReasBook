/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_4
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Theorem 6.5.13 (Shoup, Theorem 6.39): divisibility properties of the exponent

For an abelian group `G`, this file records the source's four clauses about the exponent
`m = exponentAsNat G` as atomic bridges to mathlib's `AddMonoid.exponent` API: killing integers
are exactly the multiples of `m`; `m` divides `|G|` when `G` is finite; nonzero `m` bounds the
orders of all elements; and a cyclic group has exponent `0` when infinite and `|G|` when finite.
-/

public section

universe u

namespace Ch6

/- Theorem 6.5.13 (i). The exponent divides exactly the killing integers.
Reuse the identical imported declaration from the definition. -/
#check @Ch6.kills_iff_exponentAsNat_dvd

/-- Theorem 6.5.13 (ii): if `G` has finite order, then its exponent `m` divides the group order
`|G|`, realized as `Nat.card G`. -/
theorem exponentAsNat_dvd_card {G : Type u} [AddCommGroup G] [Finite G] :
    exponentAsNat G ∣ Nat.card G := sorry

/-- Theorem 6.5.13 (iii): if the exponent `m` of `G` is nonzero, then for every `a ∈ G` the order
of `a` is finite. -/
theorem isOfFinAddOrder_of_exponentAsNat_ne_zero {G : Type u} [AddCommGroup G]
    (hm : exponentAsNat G ≠ 0) (a : G) : IsOfFinAddOrder a := sorry

/-- Theorem 6.5.13 (iii): the order of every `a ∈ G` divides the exponent `m` of `G`; together
with `isOfFinAddOrder_of_exponentAsNat_ne_zero` this gives the source's finite-order-and-divides
conclusion when `m ≠ 0`. -/
theorem addOrderOf_dvd_exponentAsNat {G : Type u} [AddCommGroup G] (a : G) :
    addOrderOf a ∣ exponentAsNat G := sorry

/-- Theorem 6.5.13 (iv), infinite case: if `G` is cyclic and infinite, then its exponent is `0`. -/
theorem cyclicity_exponentAsNat_eq_zero {G : Type u} [AddCommGroup G] [IsAddCyclic G]
    [Infinite G] : exponentAsNat G = 0 := sorry

/-- Theorem 6.5.13 (iv), finite case: if `G` is cyclic, then its exponent is `|G|`, realized as
`Nat.card G`. -/
theorem cyclicity_exponentAsNat_eq_card {G : Type u} [AddCommGroup G] [IsAddCyclic G] :
    exponentAsNat G = Nat.card G := sorry

end Ch6

end
