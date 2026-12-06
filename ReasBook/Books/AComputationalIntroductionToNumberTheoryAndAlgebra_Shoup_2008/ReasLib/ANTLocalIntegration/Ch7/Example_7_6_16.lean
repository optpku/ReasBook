/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Example 7.6.16: viewing `R[X]/(f)` as the subring `R` together with a root of `f`

Source Example 7.55. Let `f` be a polynomial over a commutative ring `R` with `deg f = ℓ`,
`ℓ > 0`, and unit leading coefficient. The natural map `ρ : R[X] ⟶ E := R[X]/(f)` sends `g` to
its residue class `[g]_f`, and `τ : R ⟶ E` is the restriction of `ρ` to the constants. The
quotient `E` is mathlib's `AdjoinRoot f`, `ρ` is `AdjoinRoot.mk f`, `τ` is `AdjoinRoot.of f`,
and `ξ := [X]_f` is `AdjoinRoot.root f`; these canonical owners are used directly, without local
aliases.

Clause (1) is the evaluation identification `ρ g = g(ξ)`, stated through
`Polynomial.aeval (AdjoinRoot.root f)`, whose coefficient map is `AdjoinRoot.of f`. Clause (2) is
the source's conclusion that `τ` is injective, so `R` is regarded as a subring of `E`.

The remaining observations of the source are owned by the project item `Proposition 7.6.2`:
`f(ξ) = 0` is `proposition_7_6_2_isRoot_root`, congruence `g(ξ) = h(ξ) ↔ g ≡ h (mod f)` is
`proposition_7_6_2_mk_eq_iff_dvd_sub`, and generation `E = R[ξ]` together with uniqueness of
degree-`< ℓ` representatives is `proposition_7_6_2_adjoin_root` and
`proposition_7_6_2_existsUnique_representative`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

open Polynomial

/-- Example 7.6.16 (1). The residue map `ρ = AdjoinRoot.mk f` is polynomial evaluation at
`ξ = AdjoinRoot.root f`: for every `g : R[X]`,
`[g]_f = g(ξ) = ∑ᵢ τ(aᵢ) ξⁱ`, where `Polynomial.aeval (AdjoinRoot.root f)` evaluates the
coefficients through the canonical algebra structure of `AdjoinRoot f`, whose coefficient map is
`τ = AdjoinRoot.of f`. -/
theorem ch7_example_7_6_16_quotientMap_eq_eval {R : Type u} [CommRing R] {f : Polynomial R}
    (g : Polynomial R) :
    AdjoinRoot.mk f g = Polynomial.aeval (AdjoinRoot.root f) g :=
  sorry

/-- Example 7.6.16 (2). The coefficient map `τ = AdjoinRoot.of f : R ⟶ R[X]/(f)` is injective
when `deg f = ℓ > 0` and the leading coefficient of `f` is a unit, so `R` is regarded as a
subring of `E = AdjoinRoot f`. -/
theorem ch7_example_7_6_16_coefficientMap_injective {R : Type u} [CommRing R]
    {f : Polynomial R} (hdeg : 0 < f.natDegree) (hunit : IsUnit f.leadingCoeff) :
    Function.Injective (AdjoinRoot.of f) :=
  sorry

end Ch7

end
