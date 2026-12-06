/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Group.Hom.Defs

/-!
# Exercise 2.5.1: the Chinese remainder map is compatible with powers

Let `θ : Z_n → Z_{n_1} × ⋯ × Z_{n_k}` be the Chinese remainder map of Theorem 2.8, where the
moduli `n_1, …, n_k` are pairwise relatively prime, `θ([a]_n) = ([a]_{n_1}, …, [a]_{n_k})`, and
suppose `θ(α) = (α_1, …, α_k)`. The exercise asks to show `θ(α^m) = (α_1^m, …, α_k^m)` for every
non-negative integer `m`, and to show that the same identity holds for every integer `m` when
`α ∈ Z_n^*`.

Translation used below: the map `θ` of Theorem 2.8 is mathlib's `ZMod.prodEquivPi`, the ring
equivalence `ZMod (∏ i, a i) ≃+* Π i, ZMod (a i)` for a `Fintype`-indexed family `a` of pairwise
coprime moduli; the source's finite list `n_1, …, n_k` is the family `a : ι → ℕ` with
`n = ∏ i, a i`; the source's componentwise definition `θ([a]_n) = ([a]_{n_1}, …, [a]_{n_k})` is the
`@[simp]` lemma `ZMod.prodEquivPi_apply`; and `α ∈ Z_n^*` is a unit of the residue ring, i.e. a
term of the unit group `(ZMod (∏ i, a i))ˣ`. The source's tuple notation `(α_1, …, α_k)` is
recovered as the function `fun i ↦ ZMod.prodEquivPi a h α i`.

Both exponent clauses are instances of the hom-compatibility of `θ`: `RingEquiv.map_pow` for
non-negative exponents, and `MonoidHomClass.map_zpow` for integer exponents on the unit group. The
componentwise `_apply` companions rewrite component-by-component, exposing the source's tuple
form; the units bridge `ZMod.prodEquivPi_units` restricts `θ` to the unit groups.
-/

public section

open scoped Function

universe u

namespace ZMod

/-- Exercise 2.5.1 (1): for every non-negative integer `m` the Chinese remainder map `θ` — the
ring equivalence `ZMod.prodEquivPi` — commutes with powers, `θ(α ^ m) = θ(α) ^ m`. Reading `θ(α)`
as the source's tuple `(α_1, …, α_k)`, this is `θ(α^m) = (α_1^m, …, α_k^m)`. -/
theorem prodEquivPi_pow {ι : Type u} [Fintype ι] (a : ι → ℕ) (h : Pairwise (Nat.Coprime on a))
    (α : ZMod (∏ i, a i)) (m : ℕ) :
    prodEquivPi a h (α ^ m) = (prodEquivPi a h α) ^ m :=
  sorry

/-- Exercise 2.5.1 (2), componentwise: for every non-negative integer `m` and every index `i`, the
`i`-th component of `θ(α ^ m)` is the `m`-th power of the `i`-th component of `θ(α)`, i.e.
`θ(α^m)_i = α_i^m`. This is the source's tuple identity `θ(α^m) = (α_1^m, …, α_k^m)` unfolded with
`ZMod.prodEquivPi_apply`. -/
theorem prodEquivPi_pow_apply {ι : Type u} [Fintype ι] (a : ι → ℕ) (h : Pairwise (Nat.Coprime on a))
    (α : ZMod (∏ i, a i)) (m : ℕ) (i : ι) :
    prodEquivPi a h (α ^ m) i = (prodEquivPi a h α i) ^ m :=
  sorry

/-- The units bridge for Exercise 2.5.1: restriction of the Chinese remainder map `θ` to the unit
groups, `(ZMod (∏ i, a i))ˣ ≃* (Π i, ZMod (a i))ˣ`. Its underlying function is the restriction of
`ZMod.prodEquivPi` to units (`Units.map`), so it moves `α ∈ Z_n^*` to the componentwise unit tuple
and back; this is what makes the all-integer exponent clause meaningful. -/
noncomputable def prodEquivPi_units {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) :
    (ZMod (∏ i, a i))ˣ ≃* (Π i, ZMod (a i))ˣ :=
  MulEquiv.ofBijective (Units.map (prodEquivPi a h).toMonoidHom)
    (Units.map_bijective (prodEquivPi a h).bijective)

/-- Companion to `ZMod.prodEquivPi_units`: on an explicit unit `x` of `ZMod (∏ i, a i)` the units
bridge agrees with `θ` on the underlying residue,
`((prodEquivPi_units a h x : (Π i, ZMod (a i))ˣ) : Π i, ZMod (a i))
= prodEquivPi a h (x : ZMod (∏ i, a i))`. This records the intended property of the bridge and lets
later items rewrite the unit-level statement in ring-level terms. -/
theorem prodEquivPi_units_apply {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (x : (ZMod (∏ i, a i))ˣ) :
    ((prodEquivPi_units a h x : (Π i, ZMod (a i))ˣ) : Π i, ZMod (a i))
      = prodEquivPi a h (x : ZMod (∏ i, a i)) :=
  sorry

/-- Exercise 2.5.1 (3): if `α ∈ Z_n^*`, i.e. `α` is a unit of `ZMod (∏ i, a i)`, then the Chinese
remainder map commutes with powers for every integer exponent, `θ(α ^ m) = θ(α) ^ m`, where now
`θ(α)` is the componentwise unit `prodEquivPi a h (α : ZMod (∏ i, a i))`. Reading `θ(α)` as the
tuple `(α_1, …, α_k)`, this is the source's identity `θ(α^m) = (α_1^m, …, α_k^m)` for all
`m ∈ ℤ`. -/
theorem prodEquivPi_zpow {ι : Type u} [Fintype ι] (a : ι → ℕ) (h : Pairwise (Nat.Coprime on a))
    (u : (ZMod (∏ i, a i))ˣ) (m : ℤ) :
    prodEquivPi a h ((u ^ m : (ZMod (∏ i, a i))ˣ) : ZMod (∏ i, a i))
      = ((prodEquivPi_units a h u ^ m : (Π i, ZMod (a i))ˣ) : Π i, ZMod (a i)) :=
  sorry

/-- Exercise 2.5.1 (4), componentwise: for every unit `u` of `ZMod (∏ i, a i)` (the source's
`α ∈ Z_n^*`), every integer exponent `m`, and every index `i`, the `i`-th component of `θ(u ^ m)`
is the `m`-th power of the `i`-th component of the componentwise unit `θ(u)`, i.e.
`θ(α^m)_i = α_i^m` for `m ∈ ℤ`. -/
theorem prodEquivPi_zpow_apply {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (u : (ZMod (∏ i, a i))ˣ) (m : ℤ) (i : ι) :
    prodEquivPi a h ((u ^ m : (ZMod (∏ i, a i))ˣ) : ZMod (∏ i, a i)) i
      = ((prodEquivPi_units a h u ^ m : (Π i, ZMod (a i))ˣ) : Π i, ZMod (a i)) i :=
  sorry

/-- Source-faithful bridge for Exercise 2.5.1: given the source's setup that `θ(α)` is the tuple
`(α_1, …, α_k)`, expressed componentwise as `∀ i, prodEquivPi a h α i = αFam i`, the exercise
conclusion holds componentwise in the tuple coordinates,
`∀ i, prodEquivPi a h (α ^ m) i = αFam i ^ m`, for every non-negative integer `m`. This recovers
the literal source wording without making the substitution the root owner. -/
theorem prodEquivPi_pow_apply_of_apply_eq {ι : Type u} (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) [Fintype ι] (α : ZMod (∏ i, a i)) (αFam : Π i, ZMod (a i))
    (m : ℕ) (hα : ∀ i, prodEquivPi a h α i = αFam i) :
    ∀ i, prodEquivPi a h (α ^ m) i = αFam i ^ m :=
  sorry

-- Canonical mathlib owners underlying Exercise 2.5.1: the Chinese remainder map `θ` and its
-- componentwise definition, the two-modulus shadow, the generic power/zpower compatibility of ring
-- and monoid homs, and the units restriction.
#check ZMod.prodEquivPi
#check ZMod.prodEquivPi_apply
#check ZMod.chineseRemainder
#check map_pow
#check map_zpow
#check Units.map
#check Units.map_injective
#check Units.map_bijective

end ZMod

end
