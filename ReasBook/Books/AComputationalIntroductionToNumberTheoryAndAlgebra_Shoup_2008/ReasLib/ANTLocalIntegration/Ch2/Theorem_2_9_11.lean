/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Theorem 2.9.11: the product of the units `Z*_{p^e}` equals `-1`

Source (Shoup, Theorem 2.28, §2.8.2 "Quadratic residues modulo `p^e`"): let `p` be an odd prime
and let `e` be a positive integer. Then

```text
∏_{β ∈ Z*_{p^e}} β = - 1
```

i.e. the product of all the elements of the unit group `Z*_{p^e}` of the residue ring `Z_{p^e}` is
`-1`. This is the prime-power generalization of Wilson's theorem (source Theorem 2.22: the case
`e = 1`, `∏_{β ∈ Z*_p} β = -1`), stated without proof in the source as an analogue of Theorems
2.19–2.23.

Translation dictionary used below: the residue ring `Z_{p^e}` is `ZMod (p ^ e)` and its unit group
`Z*_{p^e}` is `(ZMod (p ^ e))ˣ`; the set-indexed product over the whole unit group is the
`Finset.univ` product `∏ β : (ZMod (p ^ e))ˣ, β`. Primality is carried as the canonical
instance `[Fact p.Prime]`; the source's oddness `Odd p` and positivity `0 < e` are explicit
hypotheses rather than typeclass data. Both side conditions are mathematically necessary: when
`e = 0` we have `ZMod (p ^ 0) = ZMod 1`, whose unit group is trivial, so the product is
`1 ≠ -1`.

No mathlib owner states this prime-power identity directly. The domain-level owner
`FiniteField.prod_univ_units_id_eq_neg_one` (`[CommRing K] [IsDomain K] [Fintype Kˣ]` gives
`∏ x : Kˣ, x = -1`) requires `IsDomain K`, which holds only at the prime modulus `p` (i.e.
`e = 1`, where the identity is Wilson's theorem). For `e ≥ 2` the residue ring `ZMod (p ^ e)`
has zero divisors, so `IsDomain` is unavailable and that owner does not apply. The identity for
`e ≥ 2` instead follows from the finite-commutative-group involution argument
(`Finset.prod_involution`): pairing `β` with `β⁻¹` reduces the product to the self-inverse
units, and since `(ZMod (p ^ e))ˣ` is cyclic for odd `p` (`ZMod.isCyclic_units_of_prime_pow`)
its only self-inverse elements are `1` and `-1`, whose product is `-1`. The labeled declaration
below is the source-facing statement; the domain owner and the prime case are recorded as
canonical `#check` anchors (`FiniteField.prod_univ_units_id_eq_neg_one` only as the `e = 1` /
Wilson anchor).
-/

public section

namespace ZMod

/-- Theorem 2.9.11: let `p` be an odd prime and `e` a positive integer. Then the product of all
the elements of the unit group `Z*_{p^e} = (ZMod (p ^ e))ˣ` is `-1`, i.e.
`∏ β : (ZMod (p ^ e))ˣ, β = -1`. This is the prime-power generalization of Wilson's theorem
(the case `e = 1`). It is not an instance of the domain-level owner
`FiniteField.prod_univ_units_id_eq_neg_one`, which needs `IsDomain (ZMod (p ^ e))` and so only
applies at the prime modulus; for `e ≥ 2` the product is `-1` because the involution
`β ↦ β⁻¹` (`Finset.prod_involution`) leaves only the self-inverse units, which are `±1` as
`(ZMod (p ^ e))ˣ` is cyclic for odd `p`. -/
theorem prod_univ_units_prime_pow_eq_neg_one (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) :
    ∏ β : (ZMod (p ^ e))ˣ, β = -1 :=
  sorry

end ZMod

end

-- Canonical anchors for this item. The main theorem above is a new source-facing declaration,
-- not pure reuse: no mathlib owner covers `(ZMod (p ^ e))ˣ` for `e ≥ 2`. The domain-level owner
-- is anchored only as the prime case `e = 1` (Wilson), where `IsDomain (ZMod p)` holds.
#check @FiniteField.prod_univ_units_id_eq_neg_one
#check @ZMod.wilsons_lemma
#check @ZMod.isCyclic_units_of_prime_pow
