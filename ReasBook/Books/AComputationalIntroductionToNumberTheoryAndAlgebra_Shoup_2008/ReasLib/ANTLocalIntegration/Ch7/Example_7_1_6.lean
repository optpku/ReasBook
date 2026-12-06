/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Equiv

/-!
# Example 7.1.6: the direct product of finitely many rings

Shoup, Example 7.7 (carried under this item's label `Example 7.1.6`): if `R₁, …, Rₖ` are rings,
then the direct product `S := R₁ × ⋯ × Rₖ`, consisting of all `k`-tuples `(a₁, …, aₖ)` with
`aᵢ ∈ Rᵢ`, is a ring under componentwise addition and multiplication, with additive identity
`(0_{R₁}, …, 0_{Rₖ})` and multiplicative identity `(1_{R₁}, …, 1_{Rₖ})`. When
`R = R₁ = ⋯ = Rₖ`, the `k`-fold direct product of `R` is denoted `R^{×k}`. Throughout Chapter 7
"ring" means commutative ring with unity, so the factor assumptions are `CommRing`.

Translation: the source's `k`-tuple product is the dependent function type `∀ i, R i` over the
index type `Fin k`, and `R^{×k}` is the function type `Fin k → R`. The ring structure is mathlib's
registered instance `Pi.commRing` on `∀ i, R i`: componentwise addition and multiplication are
`Pi.add_apply` and `Pi.mul_apply`, the additive and multiplicative identities are the constant
tuples `0` and `1` (`Pi.zero_apply`, `Pi.one_apply`), and changing each factor by a ring
isomorphism changes the product by the ring isomorphism `RingEquiv.piCongrRight`. No new ring
owner, product type, or instance is introduced; the declarations below are thin source-facing
specializations of that API.
-/

public section

universe v

namespace Ch7

/-- Example 7.1.6: for commutative rings `R₁, …, Rₖ` with unity, the direct product
`S := R₁ × ⋯ × Rₖ`, represented as the dependent `k`-tuple type `∀ i : Fin k, R i`, is a ring
under componentwise addition and multiplication (mathlib's canonical `Pi.commRing`). -/
theorem example_7_1_6 (k : ℕ) (R : Fin k → Type v) [∀ i, CommRing (R i)] :
    Nonempty (CommRing (∀ i : Fin k, R i)) :=
  sorry

/-- Example 7.1.6: addition on the direct product `R₁ × ⋯ × Rₖ` is defined componentwise. -/
theorem example_7_1_6_add_apply (k : ℕ) (R : Fin k → Type v) [∀ i, CommRing (R i)]
    (a b : ∀ i : Fin k, R i) (i : Fin k) :
    (a + b) i = a i + b i :=
  sorry

/-- Example 7.1.6: multiplication on the direct product `R₁ × ⋯ × Rₖ` is defined
componentwise. -/
theorem example_7_1_6_mul_apply (k : ℕ) (R : Fin k → Type v) [∀ i, CommRing (R i)]
    (a b : ∀ i : Fin k, R i) (i : Fin k) :
    (a * b) i = a i * b i :=
  sorry

/-- Example 7.1.6: the additive identity of the direct product is the tuple of factor
zeros `(0_{R₁}, …, 0_{Rₖ})`. -/
theorem example_7_1_6_zero_apply (k : ℕ) (R : Fin k → Type v) [∀ i, CommRing (R i)]
    (i : Fin k) :
    (0 : ∀ i : Fin k, R i) i = 0 :=
  sorry

/-- Example 7.1.6: the multiplicative identity of the direct product is the tuple of factor
ones `(1_{R₁}, …, 1_{Rₖ})`. -/
theorem example_7_1_6_one_apply (k : ℕ) (R : Fin k → Type v) [∀ i, CommRing (R i)]
    (i : Fin k) :
    (1 : ∀ i : Fin k, R i) i = 1 :=
  sorry

/-- Example 7.1.6: when `R = R₁ = ⋯ = Rₖ`, the `k`-wise direct product `R^{×k}`, represented as
`Fin k → R`, is a ring under componentwise addition and multiplication. -/
theorem example_7_1_6_equal_factors (k : ℕ) (R : Type v) [CommRing R] :
    Nonempty (CommRing (Fin k → R)) :=
  sorry

/- Canonical mathlib owners and computation rules for Example 7.1.6. -/
#check @Pi.commRing
#check @Pi.add_apply
#check @Pi.mul_apply
#check @Pi.zero_apply
#check @Pi.one_apply
#check @RingEquiv.piCongrRight

end Ch7

end
