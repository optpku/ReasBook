/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.NatPowAssoc
public import Mathlib.Algebra.Ring.Basic

/-!
# Notation 7.1.1: iterated products and powers in a commutative ring

Shoup, §7.1: for `a₁, ..., aₖ ∈ R`, the product `a₁⋯aₖ` needs no parentheses because
multiplication is associative, and its value is unchanged by reordering the factors because
multiplication is commutative; it is written `∏ i = 1..k, aᵢ`. When `k = 0` this product is
`1_R`, and when `a = a₁ = ⋯ = aₖ` it is written `a ^ k`. For nonnegative integers `k`, `ℓ`
the usual power laws (7.1) hold:

`(a ^ ℓ) ^ k = a ^ (k * ℓ) = (a ^ k) ^ ℓ`, `a ^ (k + ℓ) = a ^ k * a ^ ℓ`, and
`(a * b) ^ k = a ^ k * b ^ k`.

These conventions are already owned by mathlib. The parenthesization- and order-independent
product is `Finset.prod` over the index set `Finset.range k` (the source's `i = 1..k`), with the
empty product supplied by
`Finset.prod_range_zero`. Powers are the canonical natural powers of the multiplicative
monoid of `R`, and (7.1) is recorded by `npow_mul`, `npow_mul'`,
`npow_add`, and `mul_pow`. This notation item therefore introduces no new
declaration; the labeled main entry is the typed `#check` block below.
-/

public section

universe u

variable {R : Type u} [CommRing R]
variable (a b : R) (k ℓ : ℕ) (f : Fin k → R)

open Finset

/-
Notation 7.1.1 (1): `(a ^ ℓ) ^ k = a ^ (k * ℓ) = (a ^ k) ^ ℓ`. -/
#check (@npow_mul' R _ _ _ a k ℓ : a ^ (k * ℓ) = (a ^ ℓ) ^ k)
#check (@npow_mul R _ _ _ a k ℓ : a ^ (k * ℓ) = (a ^ k) ^ ℓ)

/-
Notation 7.1.1 (2): `a ^ (k + ℓ) = a ^ k * a ^ ℓ`. -/
#check (@npow_add R _ _ _ k ℓ a : a ^ (k + ℓ) = a ^ k * a ^ ℓ)

/-
Notation 7.1.1 (3): `(a * b) ^ k = a ^ k * b ^ k`. -/
#check (@mul_pow R _ a b k : (a * b) ^ k = a ^ k * b ^ k)

/-
Notation 7.1.1 (4): the product `a₁⋯aₖ` is the parenthesization- and order-independent
finite product `∏ i : Fin k, f i` (the source's `∏ i = 1..k, aᵢ`, reindexed); it equals `1_R`
when there are no factors; and when `a = a₁ = ⋯ = aₖ` the product is the power `a ^ k`. -/
#check ((∏ i : Fin k, f i) : R)
#check (@Finset.prod_range_zero R _ (fun _ : ℕ ↦ a) : (∏ _ ∈ Finset.range 0, a) = 1)
theorem Ch7.prod_const_fin (a : R) (k : ℕ) :
    (∏ _ : Fin k, a) = a ^ k := by
  sorry

#check @Finset.prod_equiv

end
