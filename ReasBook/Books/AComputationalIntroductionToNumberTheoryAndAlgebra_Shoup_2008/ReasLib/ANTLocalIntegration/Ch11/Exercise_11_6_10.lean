/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6_Representation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1_DiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Exercise 11.6.10: two distinct representations determine `log_γ α`

Source (Shoup, §11.3, Exercise 11.6.10, using the notation of the representation exercise): let `p`
be a prime, `q` a prime dividing `p - 1`, `γ ∈ Z_p^*` generating a subgroup `G` of order `q`, and
`α ∈ G`. A representation of `δ ∈ G` with respect to `γ` and `α` is a pair `(r, s)` with
`0 ≤ r, s < q` and `γ ^ r * α ^ s = δ` (the owner `DiscreteLog.Representation`). Given two
*distinct* representations `(r₁, s₁)` and `(r₂, s₂)` of the same `δ`, one can efficiently compute
`log_γ α`.

Concretely, from `γ ^ r₁ * α ^ s₁ = δ = γ ^ r₂ * α ^ s₂` one obtains, in `ℤ_q`,
`(s₁ - s₂) · log_γ α = r₂ - r₁`; since `q` is prime and `0 ≤ s₁, s₂ < q`, distinct representations
have `s₁ ≠ s₂`, so `s₁ - s₂` is a unit of `ℤ_q` and
`log_γ α = (r₂ - r₁) · (s₁ - s₂)⁻¹` in `ℤ_q`. The pair upgrade of this relation (distinct pairs give
distinct `s`) uses `pow_eq_pow_iff_modEq` and is tracked as a companion fact.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

universe u

/-- Exercise 11.6.10: two distinct representations of the same element `δ` with respect to `γ` and
`α` determine the discrete logarithm of `α` to base `γ` by the explicit `ℤ_q` formula
`log_γ α = (r₂ - r₁) · (s₁ - s₂)⁻¹`. Here `p, q` are primes with `q ∣ p - 1`,
`γ α δ : (ZMod p)ˣ`, `orderOf γ = q`, `α, δ ∈ ⟨γ⟩`, and `x₁ ≠ x₂` are two distinct
representations `x_i = (r_i, s_i)` of `δ` with `γ ^ r_i * α ^ s_i = δ`. The inverses of the two
`s`-coordinates are taken after casting to `ℤ_q`, so the source's `s₁ - s₂` is computed modulo
`q` rather than by truncated subtraction in `ℕ`. -/
theorem exercise_11_6_10 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ α δ : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (hδ : δ ∈ Subgroup.zpowers γ) (x₁ x₂ : Representation γ α δ q) (h₁₂ : x₁ ≠ x₂) :
    Ch10.logZMod γ q (hγ ▸ dvd_rfl) α hα =
      ((x₂.r : ZMod q) - (x₁.r : ZMod q)) * ((x₁.s : ZMod q) - (x₂.s : ZMod q))⁻¹ :=
  sorry

/-- Defining congruence behind Exercise 11.6.10: the two representation equations, written with the
`ℤ_q` logarithm, force `(s₁ - s₂) · log_γ α = r₂ - r₁` in `ℤ_q`. -/
theorem distinctRepresentation_logZMod_spec {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ}
    (hOrder : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (x₁ x₂ : Representation γ α δ q) :
    ((x₁.s : ZMod q) - (x₂.s : ZMod q)) * Ch10.logZMod γ q (hOrder ▸ dvd_refl q) α hα =
      (x₂.r : ZMod q) - (x₁.r : ZMod q) :=
  sorry

/-- Exercise 11.6.10 (over an arbitrary `CommGroup`): two distinct representations of the same
element `δ` determine `log_γ α` as `(r₂ - r₁) · (s₁ - s₂)⁻¹` in `ℤ_q`, provided `γ` has finite
order dividing `q` and `0 < orderOf γ`. This is the algebraic content of the source's computation,
specializing to `G = (ZMod p)ˣ` with `orderOf γ = q`. -/
theorem distinctRepresentation_logZMod {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ}
    (hOrder : orderOf γ = q) (hq : q.Prime) (hα : α ∈ Subgroup.zpowers γ)
    (x₁ x₂ : Representation γ α δ q) (h₁₂ : x₁ ≠ x₂) :
    Ch10.logZMod γ q (hOrder ▸ dvd_refl q) α hα =
      ((x₂.r : ZMod q) - (x₁.r : ZMod q)) * ((x₁.s : ZMod q) - (x₂.s : ZMod q))⁻¹ :=
  sorry

/-- Bridge from Exercise 11.6.10 to the `s`-coordinates: if `q` is prime and `γ` has finite order
dividing `q`, then two distinct representations of the same `δ` (with exponents below `q`) cannot
share their second coordinate `s`. -/
theorem distinctRepresentation_sources_ne {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ}
    (hq : q.Prime) (h : orderOf γ ∣ q) (x₁ x₂ : Representation γ α δ q) (h₁₂ : x₁ ≠ x₂) :
    x₁.s ≠ x₂.s :=
  sorry

/-- Invertibility of the source's `s₁ - s₂` in `ℤ_q`: for prime `q` and two representations whose
second coordinates differ and are below `q`, the class `s₁ - s₂` is a unit of `ℤ_q` (the inverse
used in the formula of Exercise 11.6.10 is justified). -/
theorem distinctRepresentation_sub_s_isUnit {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ}
    (hq : q.Prime) (x₁ x₂ : Representation γ α δ q) (hs : x₁.s ≠ x₂.s) :
    IsUnit (((x₁.s : ZMod q) - (x₂.s : ZMod q))) :=
  sorry

/-- Integer-valued form of Exercise 11.6.10: in the source's setting, the canonical representative
`Ch10.discreteLog γ q _ α hα ∈ {0, …, q - 1}` of `log_γ α` is the `ZMod.val` of the `ℤ_q` inverse
formula `(r₂ - r₁) · (s₁ - s₂)⁻¹`. -/
theorem exercise_11_6_10_discreteLog (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ α δ : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (hδ : δ ∈ Subgroup.zpowers γ) (x₁ x₂ : Representation γ α δ q) (h₁₂ : x₁ ≠ x₂) :
    Ch10.discreteLog γ q (hγ ▸ dvd_rfl) α hα =
      (((x₂.r : ZMod q) - (x₁.r : ZMod q)) * ((x₁.s : ZMod q) - (x₂.s : ZMod q))⁻¹).val :=
  sorry

end DiscreteLog
