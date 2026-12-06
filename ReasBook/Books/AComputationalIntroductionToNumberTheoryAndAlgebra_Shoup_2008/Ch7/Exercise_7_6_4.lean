/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Fintype.Basic

/-!
# Componentwise products of ring homomorphisms

Shoup, Exercise 7.49 (§7.4 Ring homomorphisms and isomorphisms). Given ring homomorphisms
`ρ_i : R_i →+* R_i′` for `i = 1, …, k`, the componentwise map
`ρ : R_1 × ⋯ × R_k → R_1′ × ⋯ × R_k′`, `(a_1, …, a_k) ↦ (ρ_1 a_1, …, ρ_k a_k)`, is a ring
homomorphism.

Mathlib owns the finite product `R_1 × ⋯ × R_k` as the dependent function space `∀ i, R i`
with the pointwise ring structure `Pi.ring`, and owns the coordinate projections as
`Pi.evalRingHom R i : (∀ j, R j) →+* R i`. The componentwise map is assembled as
`RingHom.pi (fun i ↦ (ρ i).comp (Pi.evalRingHom R i))`: the canonical family-assembly owner
`RingHom.pi` applied to the precomposed coordinate maps. Its value rule reproduces the source's
tuple formula, and its coordinate components are the precomposed maps.
-/

public section

universe u

/- Exercise 7.6.4: given ring homomorphisms `ρ i : R i →+* R' i` for `i` in a finite index
type `ι` (the source's `ρ_i : R_i → R_i′`, `i = 1, …, k`), the componentwise map
`(a₁, …, a_k) ↦ (ρ₁ a₁, …, ρ_k a_k)` on the product rings `∀ i, R i` and `∀ i, R' i` is a ring
homomorphism, namely the bundled homomorphism
`RingHom.pi (fun i ↦ (ρ i).comp (Pi.evalRingHom R i))`, whose value on `a : ∀ i, R i` is
`fun i ↦ ρ i (a i)` and whose coordinate components are exactly the precomposed projections. -/
#check ((fun {ι : Type u} {R R' : ι → Type u} [Fintype ι] [∀ i, Ring (R i)] [∀ i, Ring (R' i)]
    (ρ : ∀ i, R i →+* R' i) ↦ RingHom.pi (fun i ↦ (ρ i).comp (Pi.evalRingHom R i))) :
    ∀ {ι : Type u} {R R' : ι → Type u} [Fintype ι] [∀ i, Ring (R i)] [∀ i, Ring (R' i)],
      (∀ i, R i →+* R' i) → (∀ i, R i) →+* ∀ i, R' i)

end
