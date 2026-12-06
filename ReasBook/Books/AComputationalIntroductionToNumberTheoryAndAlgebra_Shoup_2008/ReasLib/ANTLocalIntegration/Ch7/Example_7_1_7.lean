/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Example 7.1.7: pointwise ring structure on `Map(I, R)` and basic ring facts

For an arbitrary set `I` and a commutative ring `R`, the set `Map(I, R)` of all functions
`f : I → R` is a commutative ring under pointwise addition and multiplication, with the
all-zero function as additive identity and the all-one function as multiplicative identity.
The passage also records the trivial-ring criterion `1 = 0 ↔ Subsingleton`, the power laws
(7.1), the finite product/distributive conventions, and the characteristic as the exponent of
the additive group, determined by the additive order of `1`.

Translation: `Map(I, R)` is mathlib's function type `I → R` with the shipped instance
`Pi.commRing`; its pointwise computation rules are `Pi.add_apply`, `Pi.mul_apply`,
`Pi.one_apply`, `Pi.zero_apply`. The trivial ring is `Subsingleton R`; the characteristic is
`ringChar R`, equivalently `CharZero R` in the infinite-order case. The declarations below are
thin source-facing bridges over this existing API; no new ring owner or instance is introduced.
-/

universe u v w

public section

namespace Ch7

/-- Example 7.1.7 (1): for an arbitrary set `I` and a commutative ring `R`, the set of all
functions `Map(I, R) = I → R` is a commutative ring, namely mathlib's canonical `Pi.commRing`
instance under the pointwise operations. -/
theorem example_7_1_7_pointwise_ring (I : Type u) (R : Type v) [CommRing R] :
    Nonempty (CommRing (I → R)) :=
  sorry

/-- Example 7.1.7 (2): the ring of functions `Map(I, R) = I → R` has pointwise addition,
`(f + g) i = f i + g i` for all `i ∈ I`. -/
theorem example_7_1_7_add_apply (I : Type u) (R : Type v) [CommRing R] (f g : I → R) (i : I) :
    (f + g) i = f i + g i :=
  sorry

/-- Example 7.1.7 (3): the ring of functions `Map(I, R) = I → R` has pointwise multiplication,
`(f * g) i = f i * g i` for all `i ∈ I`. -/
theorem example_7_1_7_mul_apply (I : Type u) (R : Type v) [CommRing R] (f g : I → R) (i : I) :
    (f * g) i = f i * g i :=
  sorry

/-- Example 7.1.7 (4): the multiplicative identity of `Map(I, R)` is the all-one function. -/
theorem example_7_1_7_one (I : Type u) (R : Type v) [CommRing R] :
    (1 : I → R) = Function.const I 1 :=
  sorry

/-- Example 7.1.7 (5): the additive identity of `Map(I, R)` is the all-zero function. -/
theorem example_7_1_7_zero (I : Type u) (R : Type v) [CommRing R] :
    (0 : I → R) = Function.const I 0 :=
  sorry

/-- Example 7.1.7 (6): a ring `R` is trivial, i.e. consists of the single element `0`, exactly
when `1_R = 0_R`; this is the two-directional trivial-ring criterion. -/
theorem example_7_1_7_one_eq_zero_iff_subsingleton (R : Type v) [CommRing R] :
    (1 : R) = 0 ↔ Subsingleton R :=
  sorry

/-- Example 7.1.7 (7): for `a₁, …, a_k ∈ R` the product `a₁ ⋯ a_k`, written as
`∏ i ∈ range k, a i`, needs no parentheses, since the product over `range (k + 1)` appends the
last factor. -/
theorem example_7_1_7_prod_range_succ (R : Type v) [CommRing R] (a : ℕ → R) (k : ℕ) :
    (∏ i ∈ Finset.range (k + 1), a i) = (∏ i ∈ Finset.range k, a i) * a k :=
  sorry

/-- Example 7.1.7 (8): the factors of a finite product can be reordered without changing its
value, since multiplication is commutative: a self-map `f` that is injective on `s` with
`f i ∈ s` permutes the index set. -/
theorem example_7_1_7_prod_reorder (R : Type v) [CommRing R] {ι : Type w} (a : ι → R)
    (s : Finset ι) (f : ι → ι) (hf : ∀ i ∈ s, f i ∈ s) (hinj : Set.InjOn f s) :
    (∏ i ∈ s, a (f i)) = ∏ i ∈ s, a i :=
  sorry

/-- Example 7.1.7 (9): by convention the product `∏ i ∈ s, a i` over an empty finite index set
is `1_R`. -/
theorem example_7_1_7_prod_empty (R : Type v) [CommRing R] {ι : Type w} (a : ι → R) :
    (∏ i ∈ (∅ : Finset ι), a i) = 1 :=
  sorry

/-- Example 7.1.7 (10): when `a = a₁ = ⋯ = a_k`, the product `a₁ ⋯ a_k` is the power `a ^ k`. -/
theorem example_7_1_7_pow_eq_prod_range (R : Type v) [CommRing R] (a : R) (k : ℕ) :
    a ^ k = ∏ i ∈ Finset.range k, a :=
  sorry

/-- Example 7.1.7 (11): the first power law (7.1), `(a ^ ℓ) ^ k = a ^ (k * ℓ)`. -/
theorem example_7_1_7_pow_mul_pow (R : Type v) [CommRing R] (a : R) (k ℓ : ℕ) :
    (a ^ ℓ) ^ k = a ^ (k * ℓ) :=
  sorry

/-- Example 7.1.7 (12): the first power law (7.1), `a ^ (k * ℓ) = (a ^ k) ^ ℓ`. -/
theorem example_7_1_7_pow_pow (R : Type v) [CommRing R] (a : R) (k ℓ : ℕ) :
    a ^ (k * ℓ) = (a ^ k) ^ ℓ :=
  sorry

/-- Example 7.1.7 (13): the second power law (7.1), `a ^ (k + ℓ) = a ^ k * a ^ ℓ`. -/
theorem example_7_1_7_pow_add (R : Type v) [CommRing R] (a : R) (k ℓ : ℕ) :
    a ^ (k + ℓ) = a ^ k * a ^ ℓ :=
  sorry

/-- Example 7.1.7 (14): the third power law (7.1), `(a * b) ^ k = a ^ k * b ^ k`. -/
theorem example_7_1_7_mul_pow (R : Type v) [CommRing R] (a b : R) (k : ℕ) :
    (a * b) ^ k = a ^ k * b ^ k :=
  sorry

/-- Example 7.1.7 (15): the distributive law for finite sums,
`(a₁ + ⋯ + a_k) (b₁ + ⋯ + b_ℓ) = ∑ i, ∑ j, a_i b_j`. -/
theorem example_7_1_7_sum_mul_sum (R : Type v) [CommRing R] {ι κ : Type w} (a : ι → R)
    (b : κ → R) (s : Finset ι) (t : Finset κ) :
    (∑ i ∈ s, a i) * (∑ j ∈ t, b j) = ∑ i ∈ s, ∑ j ∈ t, a i * b j :=
  sorry

/-- Example 7.1.7 (16): for all `m ∈ ℤ` and `a ∈ R`, the integer multiple satisfies
`m a = m (1_R · a) = (m · 1_R) a`, i.e. `m • a = (m • 1_R) * a`. -/
theorem example_7_1_7_zsmul_eq (R : Type v) [CommRing R] (m : ℤ) (a : R) :
    m • a = (m • (1 : R)) * a :=
  sorry

/-- Example 7.1.7 (17): if `m · 1_R = 0_R` then `m a = 0_R` for all `a ∈ R`. -/
theorem example_7_1_7_smul_eq_zero_of_smul_one_eq_zero (R : Type v) [CommRing R] (m : ℤ)
    (h : m • (1 : R) = 0) (a : R) : m • a = 0 :=
  sorry

/-- Example 7.1.7 (18): if the additive order of `1_R` is infinite, the characteristic of `R`
(the exponent of its additive group) is zero. -/
theorem example_7_1_7_charZero_of_infinite_addOrderOf (R : Type v) [CommRing R]
    (h : ¬ IsOfFinAddOrder (1 : R)) : CharZero R :=
  sorry

/-- Example 7.1.7 (19): the characteristic of `R` is zero exactly when the additive order of
`1_R` is infinite. -/
theorem example_7_1_7_charZero_iff_infinite_addOrderOf (R : Type v) [CommRing R] :
    CharZero R ↔ ¬ IsOfFinAddOrder (1 : R) :=
  sorry

/-- Example 7.1.7 (20): mathlib's `ringChar R` is the characteristic of `R`, and it equals
the additive order of `1_R`; this is the canonical `CharP.addOrderOf_one`/`ringChar.eq` law,
recorded with the `0`-for-infinite reading of `ringChar` in mind. -/
theorem example_7_1_7_ringChar_eq_addOrderOf (R : Type v) [CommRing R] :
    ringChar R = addOrderOf (1 : R) :=
  sorry

/-- Example 7.1.7 (21): the finite-order case of the final sentence: if `ringChar R ≠ 0` (so the
additive group of `R` is not torsion-free in the characteristic sense), the characteristic of `R`
equals the additive order of `1_R`, `ringChar R = addOrderOf 1_R`. The hypothesis is necessary
because in the zero ring `ringChar` is `0` while `addOrderOf 1 = 1`. -/
theorem example_7_1_7_ringChar_eq_addOrderOf_of_ne_zero (R : Type v) [CommRing R]
    (h : ringChar R ≠ 0) : ringChar R = addOrderOf (1 : R) :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.1.7.
#check @Pi.commRing
#check @Pi.add_apply
#check @Pi.mul_apply
#check @Pi.one_apply
#check @Pi.zero_apply
#check @Function.const
#check @subsingleton_iff_zero_eq_one
#check @pow_mul
#check @pow_mul'
#check @pow_add
#check @mul_pow
#check @Finset.prod_range_succ
#check @Finset.prod_comm
#check @Finset.prod_bij'
#check @Finset.sum_mul_sum
#check @zsmul_eq_mul'
#check @ringChar
#check @ringChar.eq
#check @CharP.ringChar_zero_iff_CharZero
#check @CharP.addOrderOf_one
