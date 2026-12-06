/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Notation 2.5.2: finite products of residue classes modulo `n`

For residue classes `α₁, …, α_k ∈ Z_n` the source writes the iterated product as
`∏_{i = 1}^{k} α_i`, and fixes the convention that this empty product equals `[1]` when
`k = 0`. It then records that if all the factors `α_i` lie in the unit group `Z_n^*`, then so
does their product, and in particular
`(∏_{i = 1}^{k} α_i)⁻¹ = ∏_{i = 1}^{k} α_i⁻¹`;
that is, the multiplicative inverse of the product is the product of the multiplicative
inverses.

Translations used below: the residue ring `Z_n` of Section 2.5 is `ZMod n`, its unit group
`Z_n^*` is `(ZMod n)ˣ`, and the finite index range `1 ≤ i ≤ k` is `Fin k` together with the
big-operator notation `∏ i, f i` (so the empty-product convention `k = 0` is the `Finset.univ`
case for `IsEmpty (Fin 0)`; reindexing `Fin k` by an `ℕ`-indexed family uses `Fintype.ofFinite`).
The ambient "`n` is a positive integer" is a precondition of the residue-class construction, so
no positivity side condition is carried here.

The underlying canonical owners are `Finset.prod_inv_distrib` for the inverse law, the generic
`Monoid`/`CommGroup` product API for closure of the product in the unit group, and the
`ZMod`/`Units` coercions; since no canonical mathlib declaration matches this iteration of the
source's product, the source-faithful statements are recorded as new declarations.
-/

public section


/-- Notation 2.5.2 (1): the empty product of residue classes equals `[1]`, i.e. the unit
`1 : ZMod n`; the convention fixing `∏_{i = 1}^{k} α_i` for `k = 0`. -/
theorem prod_of_residueClasses_zero {n : ℕ} (α : Fin 0 → ZMod n) : (∏ i, α i) = 1 :=
  sorry

/-- Notation 2.5.2 (2): if all factors `α_i` lie in the unit group `Z_n^*`, then their product
does too; a product of units of `ZMod n` is again a unit of `ZMod n`. -/
theorem isUnit_prod_of_residueClasses {n : ℕ} (k : ℕ) {α : Fin k → ZMod n}
    (h : ∀ i, IsUnit (α i)) : IsUnit (∏ i, α i) :=
  sorry

/-- Notation 2.5.2 (3): the inverse of a product of residue-class units is the product of the
inverses; stated in the unit group `Z_n^*`, `(∏_{i = 1}^{k} α_i)⁻¹ = ∏_{i = 1}^{k} α_i⁻¹`. -/
theorem prod_inv_of_residueClassUnits {n : ℕ} (k : ℕ) (α : Fin k → (ZMod n)ˣ) :
    (∏ i, α i)⁻¹ = ∏ i, (α i)⁻¹ :=
  sorry

/-- Notation 2.5.2 (4): the companion form of the inverse-of-a-product identity read in
`ZMod n` itself, `(∏_{i = 1}^{k} (α_i : ZMod n))⁻¹ = ∏_{i = 1}^{k} ((α_i⁻¹ : (ZMod n)ˣ) : ZMod n)`,
i.e. `(∏_{i = 1}^{k} α_i)⁻¹ = ∏_{i = 1}^{k} α_i⁻¹` for `α_i ∈ Z_n^*`. -/
theorem coe_prod_inv_of_residueClassUnits {n : ℕ} (k : ℕ) (α : Fin k → (ZMod n)ˣ) :
    ((∏ i, α i) : ZMod n)⁻¹ = ∏ i, (((α i)⁻¹ : (ZMod n)ˣ) : ZMod n) :=
  sorry

end

-- Canonical mathlib owners underlying Notation 2.5.2: the residue-class / unit-group dictionary,
-- the finite-product inverse law, the empty-product convention, and the unit coercions.
#check ZMod
#check ZMod.unitOfCoprime
#check ZMod.coe_unitOfCoprime
#check ZMod.unitsEquivCoprime
#check Finset.prod_inv_distrib
#check Fintype.prod_empty
#check Finset.prod_mul_distrib
#check Units.coe_prod
#check map_prod
