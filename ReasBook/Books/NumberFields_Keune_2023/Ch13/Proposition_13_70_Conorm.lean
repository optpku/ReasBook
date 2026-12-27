/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Remark_13_44_IdealPresentation
public import NumberFields_Keune_2023.Ch13.Definition_13_53
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import NumberFields_Keune_2023.Ch13.Proposition_13_99_PrimeValue

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

theorem DirichletChar.raySubgroup_le_ker_normPullback (𝔪 : Modulus K) (L : Type u) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] (χ : DirichletChar K 𝔪) :
    (𝔪.induce L).raySubgroup.subgroupOf (𝔪.induce L).coprimeSubgroup ≤
      MonoidHom.ker ((DirichletChar.coprimeIdealHom χ).comp (normHom 𝔪 L)) := by
  intro a ha
  change χ (RayClassGroup.mk 𝔪 (normHom 𝔪 L a)) = 1
  have hn : ((normHom 𝔪 L a).val : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ 𝔪.raySubgroup :=
    relNorm_mem_raySubgroup 𝔪 (I := a.val) ha
  have hq : RayClassGroup.mk 𝔪 (normHom 𝔪 L a) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hn
  rw [hq, map_one]

noncomputable def DirichletChar.conorm (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] :
    DirichletChar K 𝔪 →* DirichletChar L (𝔪.induce L) where
  toFun χ :=
    DirichletChar.ofIdealHom ((DirichletChar.coprimeIdealHom χ).comp (normHom 𝔪 L))
      (DirichletChar.raySubgroup_le_ker_normPullback 𝔪 L χ)
  map_one' := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' χ ψ := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem DirichletChar.conorm_apply (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (χ : DirichletChar K 𝔪)
    (I : (𝔪.induce L).coprimeSubgroup) :
    DirichletChar.valueAt (DirichletChar.conorm 𝔪 L χ) I =
      DirichletChar.valueAt χ (normHom 𝔪 L I) := rfl

theorem DirichletChar.conorm_eq_one_iff (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (χ : DirichletChar K 𝔪) :
    DirichletChar.conorm 𝔪 L χ = 1 ↔
      ∀ I : (𝔪.induce L).coprimeSubgroup,
        DirichletChar.valueAt χ (normHom 𝔪 L I) = 1 := by
  constructor
  · intro h I
    rw [← conorm_apply, h]
    rfl
  · intro h
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact h a

noncomputable def DirichletChar.conormKernel (𝔪 : Modulus K) (L : Type u) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] : Subgroup (DirichletChar K 𝔪) :=
  MonoidHom.ker (DirichletChar.conorm 𝔪 L)

theorem DirichletChar.mem_conormKernel_iff (𝔪 : Modulus K) (L : Type u) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] {χ : DirichletChar K 𝔪} :
    χ ∈ DirichletChar.conormKernel 𝔪 L ↔ DirichletChar.conorm 𝔪 L χ = 1 := Iff.rfl

end Modulus

end NumberField
