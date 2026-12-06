/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic

/-
Definition 18.6.6 (Shoup, §18.6). Since `φ_τ(τ)` is the zero map,
`φ_τ · α = φ_τ(τ)(α) = 0`, hence `φ_τ ∈ Ker ρ_{τ,α}` and therefore
`φ_{τ,α} ∣ φ_τ`.

The reusable owners `minimalPolyUnder`, `annIdealUnder`, `IsMinimalPolyUnder` and
`aevalSmulLinearMap` (the source map `ρ_{τ,α}`) live in
`Ch18/Theorem_18_6_4_Cyclic.lean`; this file records the consequences of Definition
18.6.6 as a thin bridge. The abstract layer `[Field F] [Ring A] [Algebra F A]
[Module A V] [IsScalarTower F A V]` with `τ : A` recovers the source's
`τ ∈ L_F(V)` by `A := Module.End F V`, and `(aeval τ g) • α` is `g(τ)(α)`.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- Definition 18.6.6 (1): a minimal polynomial `φ` of `α` under `τ` annihilates `α`, i.e.
`φ_τ(τ)(α) = 0` for the source's minimal polynomial `φ_τ`; equivalently `φ_τ` lies in the
kernel `Ker ρ_{τ,α}` of `aevalSmulLinearMap τ α`. -/
theorem minimalPolyUnder_aeval_smul_eq_zero_of_isMinimalPolyUnder
    (τ : A) (α : V) (φ : Polynomial F) (hφ : IsMinimalPolyUnder τ α φ) :
    (aeval τ φ : A) • α = 0 :=
  sorry

/-- Definition 18.6.6 (2): the minimal polynomial `φ_{τ,α}` of `α` under `τ` divides the
source's `φ_τ`, since `φ_τ` annihilates `α`. -/
theorem minimalPolyUnder_dvd_of_isMinimalPolyUnder
    (τ : A) (α : V) (φ : Polynomial F) (hφ : IsMinimalPolyUnder τ α φ) :
    minimalPolyUnder τ α ∣ φ :=
  sorry

/-- Any polynomial annihilating `α` under `τ` is divisible by the minimal polynomial
`φ_{τ,α}`: the members of `Ker ρ_{τ,α}` are exactly the multiples of `φ_{τ,α}`. -/
theorem minimalPolyUnder_dvd_of_aeval_smul_eq_zero
    (τ : A) (α : V) (f : Polynomial F) (hann : (aeval τ f : A) • α = 0) :
    minimalPolyUnder τ α ∣ f :=
  sorry

/-- Kernel form of Definition 18.6.6: `φ` lies in `Ker ρ_{τ,α}` (the kernel of
`aevalSmulLinearMap τ α`) exactly when `φ_{τ,α} ∣ φ`. -/
theorem minimalPolyUnder_dvd_iff_mem_ker_aevalSmulLinearMap
    (τ : A) (α : V) (φ : Polynomial F) :
    φ ∈ LinearMap.ker (aevalSmulLinearMap τ α) ↔ minimalPolyUnder τ α ∣ φ :=
  sorry

/-- Definition 18.6.6 specialized to an endomorphism `τ : Module.End F V`: for a nonzero
vector `α` and an endomorphism with nonzero minimal polynomial, the minimal polynomial
`φ_{τ,α}` of `α` under `τ` divides the minimal polynomial `φ_τ = minpoly F τ`. The nonzero
hypothesis on `α` ensures that `φ_{τ,α}` is itself a nonzero (monic) polynomial, matching the
source setting where `φ_τ` is the monic generator. -/
theorem minimalPolyUnder_dvd_minpoly
    (τ : Module.End F V) (α : V) (hα0 : α ≠ 0) (hτ : minpoly F τ ≠ 0) :
    minimalPolyUnder τ α ∣ minpoly F τ :=
  sorry

/-- Divisibility also holds when the vector or the operator's minimal polynomial is zero. -/
theorem vector_minpoly_dvd_operator_minpoly (τ : Module.End F V) (α : V) :
    minimalPolyUnder τ α ∣ minpoly F τ :=
  sorry

end AnnihilatingPolynomial

end
