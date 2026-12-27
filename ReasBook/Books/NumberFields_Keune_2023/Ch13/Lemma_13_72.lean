/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_70_Conorm
public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Divisor
public import NumberFields_Keune_2023.Ch14.Remark_14_31

/-! # Lemma 13.35 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

theorem DirichletChar.conormKernel_le_conormKernel (𝔪 : Modulus K) (L₁ : Type u) [Field L₁]
    [NumberField L₁] [Algebra K L₁] [FiniteDimensional K L₁] (L₂ : Type u) [Field L₂]
    [NumberField L₂] [Algebra L₁ L₂] [FiniteDimensional L₁ L₂] [Algebra K L₂]
    [FiniteDimensional K L₂] [IsScalarTower K L₁ L₂] :
    DirichletChar.conormKernel 𝔪 L₁ ≤ DirichletChar.conormKernel 𝔪 L₂ := by
  intro χ h
  rw [DirichletChar.mem_conormKernel_iff, DirichletChar.conorm_eq_one_iff] at h ⊢
  intro I
  have hm : ((𝔪.induce L₁).induce L₂).finitePart = (𝔪.induce L₂).finitePart := by
    simp [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L₁) (𝓞 L₂)]
  have hm' : ((𝔪.induce L₁).induce L₂).coprimeSubgroup = (𝔪.induce L₂).coprimeSubgroup := by
    ext a
    change (∀ p, 0 < ((𝔪.induce L₁).induce L₂).finiteExponent p → _) ↔
      (∀ p, 0 < (𝔪.induce L₂).finiteExponent p → _)
    simp only [finiteExponent, hm]
  let I' : ((𝔪.induce L₁).induce L₂).coprimeSubgroup := ⟨I.val, hm'.symm ▸ I.property⟩
  let J := (𝔪.induce L₁).normHom L₂ I'
  have he : 𝔪.normHom L₂ I = 𝔪.normHom L₁ J :=
    Subtype.ext (relNorm_tower K L₁ L₂ I.val)
  rw [he]
  exact h J

theorem DirichletChar.mem_conormKernel_of_tower (𝔪 : Modulus K) (L₁ : Type u) [Field L₁]
    [NumberField L₁] [Algebra K L₁] [FiniteDimensional K L₁] (L₂ : Type u) [Field L₂]
    [NumberField L₂] [Algebra L₁ L₂] [FiniteDimensional L₁ L₂] [Algebra K L₂]
    [FiniteDimensional K L₂] [IsScalarTower K L₁ L₂] {χ : DirichletChar K 𝔪}
    (h : χ ∈ DirichletChar.conormKernel 𝔪 L₁) : χ ∈ DirichletChar.conormKernel 𝔪 L₂ :=
  conormKernel_le_conormKernel 𝔪 L₁ L₂ h

/-- The inclusion holds for the whole relative character groups. -/
theorem extensionRayCharacters_le_of_tower
    (L₁ : Type u) [Field L₁] [NumberField L₁] [Algebra K L₁] [FiniteDimensional K L₁]
    (L₂ : Type u) [Field L₂] [NumberField L₂] [Algebra K L₂] [Algebra L₁ L₂]
    [FiniteDimensional K L₂] [IsScalarTower K L₁ L₂] :
    extensionRayCharacters K L₁ ≤ extensionRayCharacters K L₂ := by
  letI : FiniteDimensional L₁ L₂ := FiniteDimensional.right K L₁ L₂
  intro χ h
  obtain ⟨m,ψ,hχ,hψ⟩ := h
  refine ⟨m, ψ, hχ, ?_⟩
  intro I
  have hm : ((m.induce L₁).induce L₂).finitePart = (m.induce L₂).finitePart := by
    simp [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L₁) (𝓞 L₂)]
  have hm' : ((m.induce L₁).induce L₂).coprimeSubgroup = (m.induce L₂).coprimeSubgroup := by
    ext a
    change (∀ p, 0 < ((m.induce L₁).induce L₂).finiteExponent p → _) ↔
      (∀ p, 0 < (m.induce L₂).finiteExponent p → _)
    simp only [finiteExponent, hm]
  let J : ((m.induce L₁).induce L₂).coprimeSubgroup := ⟨I.val, hm'.symm ▸ I.property⟩
  let I' := (m.induce L₁).normHom L₂ J
  have he : m.normHom L₂ I = m.normHom L₁ I' :=
    Subtype.ext (relNorm_tower K L₁ L₂ I.val)
  rw [he]
  exact hψ I'

end Modulus

end NumberField
