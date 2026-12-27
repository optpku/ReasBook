/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Corollary_14_60_Dual

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFCharacter
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable [IsAbelianGalois K L]

def correspondence (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    IntermediateField K L ≃o Subgroup (Gal(L/K) →* ℂˣ) :=
  IsGalois.intermediateFieldEquivSubgroup.trans
    (CommGroup.subgroupOrderIsoSubgroupMonoidHom Gal(L/K) ℂ).dual

set_option maxHeartbeats 2000000 in
lemma factor (E : IntermediateField K L) (ξ : Gal(L/K) →* ℂˣ) :
    ξ ∈ correspondence K L E ↔ ∃ ψ : Gal(E/K) →* ℂˣ,
      ψ.comp (AlgEquiv.restrictNormalHom E) = ξ := by
  let f : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hf : f.ker = E.fixingSubgroup := IntermediateField.restrictNormalHom_ker E
  have hs : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective L
  change ξ ∈ (CommGroup.subgroupOrderIsoSubgroupMonoidHom Gal(L/K) ℂ E.fixingSubgroup).ofDual ↔ _
  rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff,← hf]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hs.hasRightInverse
    exact ⟨_,f.liftOfRightInverse_comp i hi ⟨ξ,fun {g} hg => h g hg⟩⟩
  · rintro ⟨ψ,rfl⟩ g hg
    change ψ (f g) = 1
    rw [show f g = 1 from hg,map_one]

lemma compatible (m : Modulus K) (h : m.IsArtinMapFor L (full K L))
    (E : IntermediateField K L) (ξ : Gal(E/K) →* ℂˣ) :
    embed m h (ξ.comp (AlgEquiv.restrictNormalHom E)) = embed m (NFCyclo.subfield m h E) ξ := by
  have he := NFCyclo.subfield m h E
  exact congrArg (rayCharacterPullback m) (dualArtinMulEquiv_restrictNormalHom m E _ _ h he
    (surj_coprime_of_artin m _ h) (surj_coprime_of_artin m _ he) ξ)

lemma image (m : Modulus K) (h : m.IsArtinMapFor L (full K L))
    (E : IntermediateField K L) :
    extensionRayCharacters K E = (correspondence K L E).map (embed m h) := by
  rw [range_eq m (NFCyclo.subfield m h E)]
  ext χ
  constructor
  · rintro ⟨ξ,rfl⟩
    exact ⟨_,(factor E _).mpr ⟨ξ,rfl⟩,compatible m h E ξ⟩
  · rintro ⟨ξ,hξ,rfl⟩
    obtain ⟨ψ,rfl⟩ := (factor E ξ).mp hξ
    exact ⟨ψ,(compatible m h E ψ).symm⟩

lemma level (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ m : Modulus K, m.IsArtinMapFor L (full K L) := by
  obtain ⟨m,_,h⟩ := NFReciprocity.abelian K L (by
    intro E _ _ _ _ _ _
    exact exact_support (K := K) (L := E) fun d h e => cyclic_level d h e)
  exact ⟨m,h⟩
end NumberField.NFCharacter
