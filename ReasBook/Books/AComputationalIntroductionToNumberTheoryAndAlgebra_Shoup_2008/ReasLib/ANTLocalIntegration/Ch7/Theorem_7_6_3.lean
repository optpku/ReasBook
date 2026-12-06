/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod

/-!
# Theorem 7.6.3: a family of ring homomorphisms assembles into a ring homomorphism

Shoup, Theorem 7.23 (§7.4 Ring homomorphisms and isomorphisms). Let `ρ_i : R →+* R_i′` for
`i = 1, …, k` be ring homomorphisms. Then the map
`ρ : R → R_1′ × ⋯ × R_k′`, `a ↦ (ρ_1 a, …, ρ_k a)`, is a ring homomorphism.

Mathlib owns the family product `R_1′ × ⋯ × R_k′` as the dependent function space `∀ i, R' i`
(carrying the pointwise ring structure `Pi.ring`), and owns the assembled map `ρ` as the bundled
ring homomorphism `RingHom.pi ρ : R →+* ∀ i, R' i`, whose underlying function sends `a` to the
family `i ↦ ρ i a`, exactly the source's `a ↦ (ρ_1 a, …, ρ_k a)`.

Following the decision ladder, the source-facing entry below states the defining value rule of the
bundled owner `RingHom.pi ρ` and freezes the two source-facing facts — the assembled map is the
family of the `ρ_i`, and composing it with the `i`-th coordinate projection `Pi.evalRingHom`
recovers `ρ_i`. The range `1, …, k` is the arbitrary index type `ι` (so `k` is `Fintype.card ι`
when `ι` is finite); the product `R_1′ × ⋯ × R_k′` is the dependent function space. The bridge
bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- **Theorem 7.6.3**. Given ring homomorphisms `ρ i : R →+* R' i` for `i` in the index type `ι`
(the source's `ρ_i : R → R_i′`, `i = 1, …, k`), the assembled map `ρ` into the product ring
`∀ i, R' i` (the source's `R_1′ × ⋯ × R_k′`) is the bundled ring homomorphism `RingHom.pi ρ`, and
its underlying function is `a ↦ (ρ i a)_i`: evaluating at `a` and then at the coordinate `i` gives
`ρ i a`, i.e. `(RingHom.pi ρ) a i = ρ i a`. -/
theorem theorem_7_6_3_ringHom_pi {ι : Type u} {R : Type u} {R' : ι → Type v}
    [Ring R] [∀ i, Ring (R' i)] (ρ : ∀ i, R →+* R' i) (a : R) (i : ι) :
    (RingHom.pi ρ) a i = ρ i a :=
  sorry

/-- Value companion for Theorem 7.6.3: the assembled ring homomorphism
`RingHom.pi ρ : R →+* ∀ i, R' i` is the pointwise family `fun a i ↦ ρ i a`, exposing the source's
`a ↦ (ρ_1 a, …, ρ_k a)` as a whole function rather than one coordinate at a time. -/
theorem theorem_7_6_3_ringHom_pi_apply {ι : Type u} {R : Type u} {R' : ι → Type v}
    [Ring R] [∀ i, Ring (R' i)] (ρ : ∀ i, R →+* R' i) :
    (RingHom.pi ρ : R →+* ∀ i, R' i) = fun a i ↦ ρ i a :=
  sorry

/-- Projection compatibility of Theorem 7.6.3: composing the assembled ring homomorphism
`RingHom.pi ρ` with the `i`-th coordinate projection `Pi.evalRingHom R' i : (∀ i, R' i) →+* R' i`
recovers `ρ i`. This is the universal-property statement that the family `RingHom.pi ρ` has the
`ρ i` as its coordinate components. -/
theorem theorem_7_6_3_pi_comp_evalRingHom {ι : Type u} {R : Type u} {R' : ι → Type v}
    [Ring R] [∀ i, Ring (R' i)] (ρ : ∀ i, R →+* R' i) (i : ι) :
    (Pi.evalRingHom R' i).comp (RingHom.pi ρ) = ρ i :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Theorem 7.6.3, plus the source-facing declarations.
#check @RingHom.pi
#check @RingHom.pi_apply
#check @Pi.evalRingHom
#check @RingHom.prod
#check @RingHom.prod_apply
#check @Ch7.theorem_7_6_3_ringHom_pi
#check @Ch7.theorem_7_6_3_ringHom_pi_apply
#check @Ch7.theorem_7_6_3_pi_comp_evalRingHom
