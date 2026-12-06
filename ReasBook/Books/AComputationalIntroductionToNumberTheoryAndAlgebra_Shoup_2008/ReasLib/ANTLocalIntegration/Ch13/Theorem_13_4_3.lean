/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.LinearIndependent.Map

/-!
# Theorem 13.4.3: surjectivity, injectivity and invertibility tested on a basis

Shoup, §13.4 "Linear independence and bases", **Theorem 13.4.3** (printed as Shoup Theorem 13.16):
let `{α_i}_{i = 1}^n` be a basis for an `R`-module `M`, and let `ρ : M →ₗ[R] M'` be an
`R`-linear map. Then

1. `ρ` is surjective if and only if `{ρ(α_i)}` spans `M'`;
2. `ρ` is injective if and only if `{ρ(α_i)}` is linearly independent;
3. `ρ` is an isomorphism if and only if `{ρ(α_i)}` is a basis for `M'`.

The source family `{α_i}` is a bundled basis `b : Module.Basis ι R M` over an arbitrary index type
`ι`, the image family `{ρ(α_i)}` is `fun i ↦ ρ (b i)`, and "spans `M'`" is
`Submodule.span R (Set.range (fun i ↦ ρ (b i))) = ⊤`. The three clauses are atomic
equivalences; "`ρ` is an isomorphism" is the property
`Function.Injective ρ ∧ Function.Surjective ρ`, with a companion producing the actual
linear equivalence with underlying map `ρ`.

The canonical proof-sentence `Im ρ = span{ρ(α_i)}` is the companion
`Module.Basis.range_map_basis_eq_span`, and the forward direction of clause (2) is the
project lemma `LinearIndependent.linearIndependent_map_of_injective`.
-/

public section

universe u v

namespace Module.Basis

variable {R : Type u} {M : Type v} {M' : Type v} {ι : Type v}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- The range of `ρ : M →ₗ[R] M'` is the span of the image of any basis `b` of `M`: this is the
proof sentence "`Im ρ` equals the subspace spanned by `{ρ(α_i)}`" behind Theorem 13.4.3. -/
theorem range_map_basis_eq_span (b : Module.Basis ι R M) (ρ : M →ₗ[R] M') :
    Submodule.span R (Set.range fun i ↦ ρ (b i)) = LinearMap.range ρ :=
  by
    simpa only [b.constr_self ℕ] using (b.constr_range ℕ (f := fun i ↦ ρ (b i))).symm

/-- Theorem 13.4.3 (1) (Shoup, Theorem 13.16, §13.4): an `R`-linear map `ρ : M →ₗ[R] M'` is
surjective if and only if the image `{ρ(α_i)}` of a basis `b` of `M` spans `M'`. -/
theorem surjective_iff_span_range_eq_top (b : Module.Basis ι R M) (ρ : M →ₗ[R] M') :
    Function.Surjective ρ ↔ Submodule.span R (Set.range fun i ↦ ρ (b i)) = ⊤ :=
  by rw [range_map_basis_eq_span, LinearMap.range_eq_top]

/-- Theorem 13.4.3 (2) (Shoup, Theorem 13.16, §13.4): an `R`-linear map `ρ : M →ₗ[R] M'` is
injective if and only if the image `{ρ(α_i)}` of a basis `b` of `M` is linearly independent. -/
theorem injective_iff_linearIndependent (b : Module.Basis ι R M) (ρ : M →ₗ[R] M') :
    Function.Injective ρ ↔ LinearIndependent R fun i ↦ ρ (b i) :=
  by
    constructor
    · intro h
      exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr h)
    · intro h
      simpa only [b.constr_self ℕ] using (b.injective_constr_of_linearIndependent (R₂ := ℕ) h)

/-- Theorem 13.4.3 (3) (Shoup, Theorem 13.16, §13.4): an `R`-linear map `ρ : M →ₗ[R] M'` is an
isomorphism (injective and surjective) if and only if the image `{ρ(α_i)}` of a basis `b` of `M`
is a basis of `M'`, i.e. it is the underlying family of some bundled basis
`b' : Module.Basis ι R M'`. -/
theorem bijective_iff_exists_map_basis (b : Module.Basis ι R M) (ρ : M →ₗ[R] M') :
    (Function.Injective ρ ∧ Function.Surjective ρ) ↔
      ∃ b' : Module.Basis ι R M', ⇑b' = (fun i ↦ ρ (b i)) :=
  by
    constructor
    · intro h
      exact ⟨b.map (LinearEquiv.ofBijective ρ h), by
        funext i
        simp⟩
    · rintro ⟨b', hb'⟩
      exact ⟨(injective_iff_linearIndependent b ρ).mpr (hb' ▸ b'.linearIndependent),
        (surjective_iff_span_range_eq_top b ρ).mpr (hb' ▸ b'.span_eq)⟩

/-- A linear equivalence carries a basis `b` to a basis whose underlying family is the pointwise
image `fun i ↦ e (b i)`; this is the bundled-basis reading of the claim that `{ρ(α_i)}` is a
basis of `M'`. -/
theorem coe_map_basis (b : Module.Basis ι R M) (e : M ≃ₗ[R] M') :
    ⇑(b.map e) = fun i ↦ e (b i) :=
  by
    funext i
    simp

/-- Construction companion of Theorem 13.4.3 (3): a bijective `R`-linear map `ρ : M →ₗ[R] M'`
produces the linear equivalence `M ≃ₗ[R] M'` whose underlying map is `ρ` itself. -/
noncomputable def linearEquivOfBijective (ρ : M →ₗ[R] M')
    (hρ : Function.Injective ρ ∧ Function.Surjective ρ) : M ≃ₗ[R] M' :=
  LinearEquiv.ofBijective ρ ⟨hρ.1, hρ.2⟩

/-- The linear equivalence `linearEquivOfBijective` induced by `ρ` has underlying map `ρ`. -/
theorem linearEquivOfBijective_apply (ρ : M →ₗ[R] M')
    (hρ : Function.Injective ρ ∧ Function.Surjective ρ) :
    ⇑(linearEquivOfBijective ρ hρ) = ρ :=
  by
    funext x
    exact LinearEquiv.ofBijective_apply ρ x

/-- A bijective `R`-linear map sends a basis `b` of `M` to a basis of `M'` whose underlying family
is exactly `fun i ↦ ρ (b i)`. -/
theorem coe_map_linearEquivOfBijective (b : Module.Basis ι R M) (ρ : M →ₗ[R] M')
    (hρ : Function.Injective ρ ∧ Function.Surjective ρ) :
    ⇑(b.map (linearEquivOfBijective ρ hρ)) = fun i ↦ ρ (b i) :=
  by
    simp only [coe_map_basis, linearEquivOfBijective_apply]

end Module.Basis

end
