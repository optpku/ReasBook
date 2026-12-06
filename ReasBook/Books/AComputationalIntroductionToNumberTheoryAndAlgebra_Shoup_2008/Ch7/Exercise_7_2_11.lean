/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Exercise 7.2.11: the product of two subrings is a subring

Shoup, Exercise 7.12 (carried under this item's label `Exercise 7.2.11`): if `S₁` is a subring of
`R₁` and `S₂` a subring of `R₂`, then `S₁ × S₂` is a subring of `R₁ × R₂`.

Mathlib owns exactly this construction: `Subring.prod s₁ s₂ : Subring (R₁ × R₂)` for subrings
`s₁ : Subring R₁` and `s₂ : Subring R₂`. Its carrier is the set product
`(s₁ : Set R₁) ×ˢ (s₂ : Set R₂)` by `Subring.coe_prod`, membership is componentwise by
`Subring.mem_prod`, and it is isomorphic to the product ring `s₁ × s₂` by `Subring.prodEquiv`.
The source assertion is therefore realized by the bundled `Subring.prod` construction, and this
file records it as a checked bridge to that canonical API; no new owner is introduced.
-/

variable {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
variable (s₁ : Subring R₁) (s₂ : Subring R₂) (p : R₁ × R₂)

/-
Exercise 7.2.11

For subrings `s₁ : Subring R₁` and `s₂ : Subring R₂`, the set product `s₁ ×ˢ s₂` is a subring of
the product ring `R₁ × R₂`, namely the bundled `Subring.prod s₁ s₂`, whose carrier is that set
product, whose membership is componentwise, and which is isomorphic to `s₁ × s₂`.
-/
#check (Subring.prod : Subring R₁ → Subring R₂ → Subring (R₁ × R₂))
#check (Subring.coe_prod s₁ s₂ :
  (Subring.prod s₁ s₂ : Set (R₁ × R₂)) = (s₁ : Set R₁) ×ˢ (s₂ : Set R₂))
#check (Subring.mem_prod (s := s₁) (t := s₂) (p := p) :
  p ∈ Subring.prod s₁ s₂ ↔ p.1 ∈ s₁ ∧ p.2 ∈ s₂)
#check (Subring.prodEquiv s₁ s₂ : Subring.prod s₁ s₂ ≃+* s₁ × s₂)
