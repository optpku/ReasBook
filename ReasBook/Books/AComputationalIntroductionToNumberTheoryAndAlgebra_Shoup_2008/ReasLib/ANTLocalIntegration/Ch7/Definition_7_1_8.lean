/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Definition 7.1.8: the characteristic as the exponent of the additive group

For all `m : ℤ` and `a : R` one has `m • a = m • ((1 : R) * a) = (m • (1 : R)) * a`,
so `m • (1 : R) = 0` forces `m • a = 0` for every `a : R`. Consequently, when the additive
order of `1_R` is infinite the characteristic is zero, and otherwise the characteristic equals
`addOrderOf (1 : R)`; in fact `ringChar R = addOrderOf (1 : R)` holds in all cases. The
characteristic of `R` is also the exponent `AddMonoid.exponent R` of its additive group (§6.5).

Formalization: the characteristic is mathlib's `ringChar`, so no new owner is introduced; the
declarations are thin source-facing bridges over verified mathlib API. The displayed identity
and its vanishing consequence hold for any `[Ring R]`; the `ringChar` identities are stated for
commutative ring `R`, following the chapter's convention (Definition 7.1.1) that rings are
commutative with unity.
-/

@[expose] public section

universe u

/-- Definition 7.1.8 (1): for `m : ℤ` and `a : R`, the integer multiple `m • a` equals the ring
product `(m : R) * a`, which is `m • ((1 : R) * a) = (m • (1 : R)) * a`. -/
theorem definition_7_1_8_zsmul_eq_cast_mul (R : Type u) [Ring R] (m : ℤ) (a : R) :
    m • a = (m : R) * a :=
  sorry

/-- Definition 7.1.8 (2): if `m • (1 : R) = 0`, then `m • a = 0` for every `a : R`. -/
theorem definition_7_1_8_zsmul_eq_zero_of_zsmul_one_eq_zero (R : Type u) [Ring R] (m : ℤ)
    (h : m • (1 : R) = 0) (a : R) : m • a = 0 :=
  sorry

/-- Definition 7.1.8 (3): the characteristic of `R` equals the additive order of `1_R`, both in
the finite case and in the infinite case (where `addOrderOf (1 : R) = 0`). -/
theorem definition_7_1_8_ringChar_eq_addOrderOf_one (R : Type u) [CommRing R] :
    ringChar R = addOrderOf (1 : R) :=
  sorry

/-- Definition 7.1.8 (4): the characteristic of `R` is the exponent `AddMonoid.exponent R` of the
additive group of `R` (in the sense of §6.5). -/
theorem definition_7_1_8_ringChar_eq_addMonoidExponent (R : Type u) [CommRing R] :
    ringChar R = AddMonoid.exponent R :=
  sorry

/-- Definition 7.1.8 (5): the characteristic of `R` is zero exactly when the additive order of
`1_R` is infinite, i.e. `1_R` is not of finite additive order. -/
theorem definition_7_1_8_ringChar_eq_zero_iff_infinite_addOrder (R : Type u) [CommRing R] :
    ringChar R = 0 ↔ ¬ IsOfFinAddOrder (1 : R) :=
  sorry
