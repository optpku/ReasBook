/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Remark 7.6.1: additive-group results for ring homomorphisms

For a ring homomorphism `ρ : R → R'`, all of the results of Theorem 6.19 (the additive-group
theorems) apply: `ρ 0 = 0`, `ρ a = ρ b` if and only if `a ≡ b (mod RingHom.ker ρ)`, and `ρ` is
injective if and only if `RingHom.ker ρ = {0}`.

The remark introduces no new data. Its content is already owned by mathlib (`RingHom.map_zero`,
`RingHom.ker` with `RingHom.mem_ker`, and `RingHom.injective_iff_ker_eq_bot`); the declarations
below are the source-facing bridges naming the additive-group view `RingHom.toAddMonoidHom ρ` and
recovering the textbook kernel `{0_R}` as `⊥ : Ideal R`. Theorem 7.21, which the remark previews,
is a separate item.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- **Remark 7.6.1** (1). Since a ring homomorphism `ρ : R → R'` is an additive-group
homomorphism via `RingHom.toAddMonoidHom ρ`, the additive-group results of Theorem 6.19 apply; in
particular `ρ 0_R = 0_{R'}` (`RingHom.map_zero`). As in Theorem 6.19, this only needs the
underlying additive monoids with zero, so it is stated at the source's semiring level. -/
theorem remark_7_6_1_map_zero {R : Type u} {R' : Type v} [NonAssocSemiring R]
    [NonAssocSemiring R'] (ρ : R →+* R') : ρ 0 = 0 := sorry

/-- **Remark 7.6.1** (2). Two elements have equal images under the ring homomorphism `ρ` exactly
when their difference lies in the kernel, i.e. `ρ a = ρ b` if and only if
`a ≡ b (mod RingHom.ker ρ)`. -/
theorem remark_7_6_1_eq_iff_ker {R : Type u} {R' : Type v} [Ring R] [Ring R'] (ρ : R →+* R')
    (a b : R) : ρ a = ρ b ↔ a - b ∈ RingHom.ker ρ := sorry

/-- Additive form of Remark 7.6.1 (2): `ρ a = ρ b` if and only if `ρ (a - b) = 0`, through
`RingHom.mem_ker`. -/
theorem remark_7_6_1_eq_iff_ker_sub {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') (a b : R) : ρ a = ρ b ↔ ρ (a - b) = 0 := sorry

/-- **Remark 7.6.1** (3). The ring homomorphism `ρ` is injective if and only if its kernel is
trivial, `RingHom.ker ρ = ⊥`, which is the textbook condition `Ker ρ = {0_R}`. -/
theorem remark_7_6_1_injective_iff_ker_eq_bot {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') : Function.Injective ρ ↔ RingHom.ker ρ = ⊥ := sorry

/-- Membership bridge for Remark 7.6.1 (3): the trivial ideal `⊥ : Ideal R` is the textbook set
`{0_R}`. -/
theorem remark_7_6_1_mem_bot_ker {R : Type u} [Ring R] (x : R) :
    x ∈ (⊥ : Ideal R) ↔ x = 0 := sorry

/- Remark 7.6.1: the additive-group view and the canonical mathlib owners reused above. -/
#check @RingHom.toAddMonoidHom
#check @RingHom.map_zero
#check @RingHom.ker
#check @RingHom.mem_ker
#check @RingHom.injective_iff_ker_eq_bot

end Ch7
