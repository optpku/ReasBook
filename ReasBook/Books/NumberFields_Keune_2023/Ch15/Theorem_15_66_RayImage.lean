/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Finite
public import NumberFields_Keune_2023.Ch15.Proposition_15_57_RealCriterion
public import NumberFields_Keune_2023.Ch14.Proposition_14_43
public import NumberFields_Keune_2023.Ch13.Lemma_13_40

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFImage
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFHasse NFExist NFReciprocity NFSplit MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
lemma restrict_value (n : Modulus K) (E : IntermediateField K L)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (h : n.IsArtinMapFor L φ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (hi : I ∈ n.coprimeSubgroup) :
    AlgEquiv.restrictNormalHom E (φ I) = full K E I := by
  have hh := IsFor.intermediateField n E φ h.1
  rw [← show full K L I = φ I from agree n φ h ⟨I,hi⟩]
  change I ∈ MonoidHom.eqLocus ((AlgEquiv.restrictNormalHom E).comp (full K L)) (full K E)
  apply fractionalIdeal_mem_of_prime_factors
  intro p hp
  have hd : ¬ p.asIdeal ∣ n.finitePart :=
    fun hd => hp (hi p ((finiteExponent_pos_iff_dvd n p).mpr hd))
  exact down p (Classical.byContradiction fun hu => hd (hh.1 p hu))
    (Classical.byContradiction fun hu => hd (h.1.1 p hu))

lemma restrict_level (n : Modulus K) (E : IntermediateField K L)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (h : n.IsArtinMapFor L φ) :
    n.IsArtinMapFor E (full K E) := by
  have hh := IsFor.intermediateField n E φ h.1
  apply full_artin n hh.1
  rintro _ ⟨a,ha,rfl⟩
  rw [MonoidHom.mem_ker,← restrict_value n E φ h _ (oneModSubgroup_le_primeToSubgroup n ha)]
  exact hh.2 ⟨a,ha,rfl⟩

set_option maxHeartbeats 1800000 in
/-- Descend characters through an ideal map which is known to agree with
Frobenius only on ideals prime to the larger modulus. -/
lemma represent {m n : Modulus K} (hm : m ≤ n)
    (hn : n.IsArtinMapFor L (full K L))
    (g : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hk : m.raySubgroup ≤ g.ker)
    (he : ∀ I ∈ n.coprimeSubgroup, g I = full K L I) :
    m.IsRepresentableModulo L ∧ ∀ χ ∈ DirichletChar.conormKernel m L,
      ∀ I : m.coprimeSubgroup, g I.val = 1 → χ (RayClassGroup.mk m I) = 1 := by
  have hd (t : Modulus K) (χ : DirichletChar K t) (hχ : χ ∈ DirichletChar.conormKernel t L) :
      ∃ ψ : DirichletChar K m, rayCharacterPullback t χ = rayCharacterPullback m ψ ∧
        ∀ I : m.coprimeSubgroup, g I.val = 1 → ψ (RayClassGroup.mk m I) = 1 := by
    let X : globalRayCharacters K := ⟨rayCharacterPullback t χ,⟨t,χ,rfl⟩⟩
    have hh : X ∈ DirichletCharKernel K L :=
      (NFTransport.trivial X t χ rfl).mpr ((DirichletChar.conorm_eq_one_iff t L χ).mp hχ)
    obtain ⟨ξ,hξ⟩ := (NFTransport.dual n hn).surjective ⟨X,hh⟩
    let f := (ξ.comp g).comp m.coprimeSubgroup.subtype
    have hf : m.raySubgroup.subgroupOf m.coprimeSubgroup ≤ f.ker := by
      intro I hI
      change ξ (g I.val) = 1
      rw [show g I.val = 1 from hk hI,map_one]
    let ψ := DirichletChar.ofIdealHom f hf
    refine ⟨ψ,?_,?_⟩
    · refine (congrArg (fun a : DirichletCharKernel K L => a.val.val) hξ).symm.trans ?_
      rw [NFTransport.dual_eval]
      change rayCharacterPullback n (n.dualArtin L _ hn.1 ξ).val = _
      rw [← NFCharacter.pullback_transition hm ψ]
      apply congrArg (rayCharacterPullback n)
      apply MonoidHom.ext
      intro z
      obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective z
      exact congrArg ξ (he I.val I.property).symm
    · intro I hI
      change ξ (g I.val) = 1
      rw [hI,map_one]
  constructor
  · intro t χ hχ
    obtain ⟨ψ,heq,_⟩ := hd t χ hχ
    rw [conductor_eq_of_rayCharacterPullback_eq heq]
    exact conductor_dvd ψ
  · intro χ hχ
    obtain ⟨ψ,heq,hψ⟩ := hd m χ hχ
    rw [rayCharacterPullback_injective m heq]
    exact hψ

end NumberField.NFImage
