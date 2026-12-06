/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction

/-
# The cyclic submodule `⟨α⟩_τ` is annihilated by `φ_{τ,α}` (Shoup, §18.6)

Proposition 18.6.6 (Shoup, §18.6): for a fixed `τ : A` and `α : V`, every vector
`β ∈ ⟨α⟩_τ` is annihilated by the minimal polynomial `φ_{τ,α} = minimalPolyUnder τ α`,
i.e. `(aeval τ (minimalPolyUnder τ α) : A) • β = 0`. Writing `β = g ⊙ α` for some
`g : F[X]`, the source computes
`φ_{τ,α} ⊙ (g ⊙ α) = (φ_{τ,α} g) ⊙ α = g ⊙ (φ_{τ,α} ⊙ α) = g ⊙ 0 = 0`.

The owners `cyclicSubmodule`, `annIdealUnder`, `minimalPolyUnder`, `aevalSmulLinearMap`
and `polynomialSmul` already live in `Ch18/Theorem_18_6_4_Cyclic.lean` and
`Ch18/Definition_18_6_3_ScalarAction.lean`; this file only states the proposition and its
source-facing companions. The abstract layer `[Field F] [Ring A] [Algebra F A]
[Module A V] [IsScalarTower F A V]` with `τ : A` recovers the source's `τ ∈ L_F(V)` by
`A := Module.End F V`, and `(aeval τ g) • α` is `g(τ)(α)`.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w


variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- Proposition 18.6.6: for fixed `τ : A` and `α : V`, the cyclic submodule
`⟨α⟩_τ = cyclicSubmodule τ α` is annihilated by the minimal polynomial
`φ_{τ,α} = minimalPolyUnder τ α`, i.e. every `β ∈ ⟨α⟩_τ` satisfies
`(aeval τ (minimalPolyUnder τ α) : A) • β = 0`. -/
theorem cyclicSubmodule_annihilated_by_minimalPolyUnder (τ : A) (α : V) :
    ∀ β ∈ (cyclicSubmodule τ α : Submodule F V),
      (aeval τ (minimalPolyUnder τ α : Polynomial F) : A) • β = 0 :=
  sorry

/-- Elementwise companion of Proposition 18.6.6: if `β ∈ ⟨α⟩_τ`, write `β = g ⊙ α`, then
`φ_{τ,α} ⊙ β = 0`, i.e. `(aeval τ (minimalPolyUnder τ α) : A) • β = 0`. -/
theorem minimalPolyUnder_smul_eq_zero_of_mem_cyclicSubmodule (τ : A) (α β : V)
    (hβ : β ∈ (cyclicSubmodule τ α : Submodule F V)) :
    (aeval τ (minimalPolyUnder τ α : Polynomial F) : A) • β = 0 :=
  sorry

/-- Witness form of Proposition 18.6.6 in the source notation: if `β = g ⊙ α` for some
`g : F[X]`, then `φ_{τ,α} ⊙ β = 0`. -/
theorem polynomialSmul_minimalPolyUnder_eq_zero_of_polynomialSmul (τ : A) (α β : V)
    (g : Polynomial F) (hβ : polynomialSmul τ g α = β) :
    polynomialSmul τ (minimalPolyUnder τ α : Polynomial F) β = 0 :=
  sorry

/-- Pointwise form of the source's `⟨α⟩_τ = ρ_{τ,α}(F[X])` description: every value `β` of
`g ↦ g(τ)(α)` is annihilated by `φ_{τ,α}`. -/
theorem minimalPolyUnder_smul_eq_zero_of_mem_cyclicSubmodule_image (τ : A) (α β : V)
    (g : Polynomial F) (hβ : β = (aeval τ g : A) • α) :
    (aeval τ (minimalPolyUnder τ α : Polynomial F) : A) • β = 0 :=
  sorry

end AnnihilatingPolynomial

end
