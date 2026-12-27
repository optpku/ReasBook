/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Data.Complex.Basic

@[expose] public section

noncomputable section

universe u

namespace Representation

open scoped Classical in
/-- The regular character `n_G` of a finite group `G`: the character of the regular representation
of `G` on `ℂ[G]`, taking the value `#G` at `1` and the value `0` at every `g ≠ 1`. -/
def regularCharacter (G : Type u) [Group G] [Fintype G] : G → ℂ :=
  fun g ↦ if g = 1 then (Fintype.card G : ℂ) else 0

/-- A character `χ : G → ℂ` of a group `G`, viewed as a character of the top subgroup
`⊤ ≤ G`. Values on `⊤` are values of `χ` on the underlying elements of `G`. -/
def topCharacter {G : Type u} [Group G] (χ : G → ℂ) : (⊤ : Subgroup G) → ℂ :=
  fun σ ↦ χ (σ : G)

variable {G : Type u} [Group G] [Fintype G]

open scoped Classical in
/-- The by `χ` induced character of `G` from the subgroup `H ≤ G`: the character of the induced
representation of `G`, whose value at `σ : G` is
`(#H)⁻¹ * ∑_{τ : G, τ⁻¹ * σ * τ ∈ H} χ(τ⁻¹ * σ * τ)`. -/
def inducedCharacter (H : Subgroup G) (χ : H → ℂ) : G → ℂ :=
  fun σ ↦ (Fintype.card H : ℂ)⁻¹ *
    ∑ τ : G, if h : τ⁻¹ * σ * τ ∈ H then χ ⟨τ⁻¹ * σ * τ, h⟩ else 0

open scoped Classical in
theorem inducedCharacter_bot_trivial :
    inducedCharacter (⊥ : Subgroup G) (fun _ ↦ 1) = regularCharacter G := by
  classical
  funext g
  by_cases hg : g = 1
  · subst g
    simp [inducedCharacter, regularCharacter, nsmul_eq_mul]
  · have h₁ (x : G) : x * g * x⁻¹ ≠ 1 := by
      intro he
      apply hg
      calc
        g = x⁻¹ * (x * g * x⁻¹) * x := by group
        _ = 1 := by rw [he]; simp
    have h₂ (x : G) : x⁻¹ * g * x ≠ 1 := by
      simpa only [inv_inv] using h₁ x⁻¹
    simp [inducedCharacter, regularCharacter, Subgroup.mem_bot, hg, h₂]

open scoped Classical in
theorem regularCharacter_eq_character_leftRegular [FiniteDimensional ℂ (MonoidAlgebra ℂ G)] :
    (Representation.leftRegular ℂ G).character = regularCharacter G := by
  classical
  funext g
  let b : Module.Basis G ℂ (MonoidAlgebra ℂ G) := MonoidAlgebra.basis G ℂ
  have hb (i : G) : (Representation.leftRegular ℂ G) g (b i) = b (g * i) := by
    simp only [b, MonoidAlgebra.basis_apply]
    apply Representation.ofMulAction_single
  change LinearMap.trace ℂ (MonoidAlgebra ℂ G) ((Representation.leftRegular ℂ G) g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hb, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hg : g = 1
  · subst g
    simp [regularCharacter, nsmul_eq_mul]
  · have h₁ (i : G) : g * i ≠ i := by
      intro he
      exact hg (mul_right_cancel (he.trans (one_mul i).symm))
    have h₂ (i : G) : i ≠ g * i := Ne.symm (h₁ i)
    simp [regularCharacter, hg, h₁]

end Representation
