/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47
public import NumberFields_Keune_2023.Ch14.Proposition_14_59
public import NumberFields_Keune_2023.Ch14.Remark_14_31
public import NumberFields_Keune_2023.Ch13.Definition_13_56_Conductor
public import Mathlib.GroupTheory.FiniteAbelian.Duality

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFCharacter
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

lemma induce_le_of_le {m n : Modulus K} (h : m ≤ n) :
    m.induce L ≤ n.induce L := by
  constructor
  · rw [induce_finitePart, induce_finitePart, Ideal.dvd_iff_le]
    exact Ideal.map_mono (Ideal.dvd_iff_le.mp h.1)
  · intro w hw
    obtain ⟨v,hv,hvw⟩ := (mem_induce_infinitePart _ _).mp hw
    exact (mem_induce_infinitePart _ _).mpr ⟨v,h.2 hv,hvw⟩

lemma pullback_transition {m n : Modulus K} (h : m ≤ n) (ψ : DirichletChar K m) :
    rayCharacterPullback n (ψ.comp (RayClassGroup.transition h)) = rayCharacterPullback m ψ := by
  apply MonoidHom.ext
  intro x
  change ψ (RayClassGroup.transition h (x.val n)) = ψ (x.val m)
  exact congrArg ψ (x.property h)

set_option maxHeartbeats 2000000 in
lemma normTrivial_transition {m n : Modulus K} (h : m ≤ n) (ψ : DirichletChar K m)
    (hψ : ∀ I : (m.induce L).coprimeSubgroup, ψ (RayClassGroup.mk m (m.normHom L I)) = 1) :
    ∀ I : (n.induce L).coprimeSubgroup,
      (ψ.comp (RayClassGroup.transition h)) (RayClassGroup.mk n (n.normHom L I)) = 1 := by
  intro I
  let J : (m.induce L).coprimeSubgroup :=
    ⟨I.val, coprimeSubgroup_le (induce_le_of_le (L := L) h) I.property⟩
  have he : RayClassGroup.transition h (RayClassGroup.mk n (n.normHom L I)) =
      RayClassGroup.mk m (m.normHom L J) := rfl
  change ψ (RayClassGroup.transition h (RayClassGroup.mk n (n.normHom L I))) = 1
  rw [he]
  exact hψ J

variable [IsAbelianGalois K L]

lemma lift_level {m n : Modulus K} (h : m ≤ n) (hm : m.IsArtinMapFor L (full K L)) :
    n.IsArtinMapFor L (full K L) :=
  full_artin _ (enlarge h hm.1.1) ((Subgroup.map_mono (oneModSubgroup_antitone_of_le h) :
    n.raySubgroup ≤ m.raySubgroup).trans hm.1.2)

def embed (m : Modulus K) (h : m.IsArtinMapFor L (full K L)) :
    (Gal(L/K) →* ℂˣ) →* (rayClassLimit K →* ℂˣ) :=
  (rayCharacterPullback m).comp ((m.artinCharacters L (full K L)).subtype.comp
    (m.dualArtin L (full K L) h.1))

lemma injective (m : Modulus K) (h : m.IsArtinMapFor L (full K L)) :
    Function.Injective (embed m h) :=
  (rayCharacterPullback_injective m).comp (Subtype.val_injective.comp
    (dualArtin_bijective m L _ h.1 (surj_coprime_of_artin m _ h)).1)

lemma stable {m n : Modulus K} (h : m ≤ n) (hm : m.IsArtinMapFor L (full K L))
    (ξ : Gal(L/K) →* ℂˣ) : embed n (lift_level h hm) ξ = embed m hm ξ := by
  unfold embed
  simp only [MonoidHom.comp_apply,Subgroup.coe_subtype]
  rw [← pullback_transition h]
  apply congrArg (rayCharacterPullback n)
  apply MonoidHom.ext
  intro y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
  rfl

set_option maxHeartbeats 2000000 in
lemma norm_iff (m : Modulus K) (h : m.IsArtinMapFor L (full K L))
    (ψ : DirichletChar K m) : ψ ∈ m.artinCharacters L (full K L) ↔
    ∀ I : (m.induce L).coprimeSubgroup, ψ (RayClassGroup.mk m (m.normHom L I)) = 1 := by
  have he := ker_artinOnCoprime_eq_relativeRaySubgroup m L _ h
  constructor
  · intro hψ I
    apply hψ
    change m.normHom L I ∈ ((full K L).comp m.coprimeSubgroup.subtype).ker
    rw [he]
    exact (show m.normSubgroup L ≤ m.relativeRaySubgroup L from le_sup_left) ⟨I.val,I.property,rfl⟩
  · intro hψ a ha
    change a ∈ ((full K L).comp m.coprimeSubgroup.subtype).ker at ha
    rw [he] at ha
    suffices m.relativeRaySubgroup L ≤ (ψ.comp (RayClassGroup.mk m)).ker from this ha
    apply sup_le
    · rintro b ⟨I,hI,hi⟩
      have hh : m.normHom L ⟨I,hI⟩ = b := Subtype.ext hi
      rw [← hh]
      exact hψ _
    · intro b hb
      change ψ (RayClassGroup.mk m b) = 1
      rw [show RayClassGroup.mk m b = 1 from (QuotientGroup.eq_one_iff _).mpr hb,map_one]

set_option maxHeartbeats 2000000 in
lemma range_eq (m : Modulus K) (h : m.IsArtinMapFor L (full K L)) :
    extensionRayCharacters K L = (embed m h).range := by
  ext χ
  constructor
  · rintro ⟨n,ψ,rfl,hψ⟩
    have i : n ≤ m ⊔ n := le_sup_right
    have j : m ≤ m ⊔ n := le_sup_left
    have ht := lift_level j h
    let φ := ψ.comp (RayClassGroup.transition i)
    have hφ : φ ∈ (m ⊔ n).artinCharacters L (full K L) :=
      (norm_iff _ ht φ).mpr (normTrivial_transition i ψ hψ)
    obtain ⟨ξ,hξ⟩ := (dualArtin_bijective _ L _ ht.1 (surj_coprime_of_artin _ _ ht)).2 ⟨φ,hφ⟩
    refine ⟨ξ,?_⟩
    rw [← stable j h]
    exact (congrArg (rayCharacterPullback (m ⊔ n)) (congrArg Subtype.val hξ)).trans (pullback_transition i ψ)
  · rintro ⟨ξ,rfl⟩
    let ψ := m.dualArtin L (full K L) h.1 ξ
    exact ⟨m,ψ.val,rfl,(norm_iff m h ψ.val).mp ψ.property⟩
end NumberField.NFCharacter
