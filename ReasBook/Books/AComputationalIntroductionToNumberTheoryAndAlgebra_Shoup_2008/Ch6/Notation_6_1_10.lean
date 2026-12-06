/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Basic

/-!
# Notation 6.1.10: integer powers and the inversion law

Shoup §6.1, multiplicative-notation paragraph. For elements `a₁, …, a_k` of an abelian group
`G` written multiplicatively, the source defines the `k`-fold power
`a^k := ∏_{i = 1}^{k} a`, and records the inversion law `(a^k)⁻¹ = (a⁻¹)^k`, written `a^{-k}`.

The `k`-fold power `a ^ k` for `k : ℤ` is exactly mathlib's canonical integer power
`HPow.hPow : G → ℤ → G`, whose nonnegative unfolding `a ^ (k : ℤ) = a ^ k` is `zpow_natCast` and
whose negative unfolding is `zpow_negSucc`. This item therefore introduces no new owner for the
power operation; it is canonical reuse plus the thin source-facing bridge law below.
-/

public section

namespace Ch6

/-
Notation 6.1.10: the source defines the `k`-fold power `a^k := ∏_{i = 1}^{k} a` for
`k : ℤ`, and records the inversion law `(a^k)⁻¹ = (a⁻¹)^k`, written `a^(-k)`.

The power `a ^ k` is mathlib's canonical integer power `HPow.hPow`, whose nonnegative
unfolding `a ^ (k : ℤ) = a ^ k` is `zpow_natCast`. The inversion law holds without
commutativity; the source's abelian hypothesis is not needed.
-/
-- Main entry: the inversion law in the source orientation `(a⁻¹)^k = (a^k)⁻¹`.
#check (inv_zpow : ∀ {α : Type} [DivisionMonoid α] (a : α) (n : ℤ), a⁻¹ ^ n = (a ^ n)⁻¹)
-- The `a^(-k)` spelling of the same law.
#check (zpow_neg : ∀ {α : Type} [DivisionMonoid α] (a : α) (n : ℤ), a ^ (-n) = (a ^ n)⁻¹)
-- The mixed form `(a⁻¹)^k = a^(-k)`.
#check (inv_zpow' : ∀ {α : Type} [DivisionMonoid α] (a : α) (n : ℤ), a⁻¹ ^ n = a ^ (-n))
-- The additive translation of the inversion law.
#check (zsmul_neg' : ∀ {α : Type} [SubtractionMonoid α] (a : α) (n : ℤ), n • (-a) = (-n) • a)
-- The unfolding `a ^ (k : ℤ) = a ^ k` matching the source's iterate product.
#check (zpow_natCast : ∀ {G : Type} [DivInvMonoid G] (a : G) (n : ℕ), a ^ (n : ℤ) = a ^ n)
