/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_90
public import NumberFields_Keune_2023.Ch15.Theorem_15_81
public import NumberFields_Keune_2023.Ch15.Proposition_15_118_HilbertClassField
public import NumberFields_Keune_2023.Ch15.Remark_15_35_SIdealClassGroup
public import NumberFields_Keune_2023.Ch15.Proposition_15_12

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFHilbert
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFExist NFReciprocity NFTransport NFDescent _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L] [IsAbelianGalois K L]

lemma not_dvd (p : HeightOneSpectrum (𝓞 K)) : ¬ p.asIdeal ∣ (Modulus.one K).finitePart :=
  fun h => p.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp h))

lemma cop (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : I ∈ (Modulus.one K).coprimeSubgroup := by
  intro p hp
  exact (not_dvd p ((finiteExponent_pos_iff_dvd _ _).mp hp)).elim

lemma unit (a : Kˣ) : a ∈ (Modulus.one K).oneModSubgroup := by
  constructor
  · intro p hp
    exact (not_dvd p ((finiteExponent_pos_iff_dvd _ _).mp hp)).elim
  · intro v hv
    exact False.elim hv

set_option maxHeartbeats 1800000 in
lemma hilbert_artin (h : NumberField.IsHilbertClassField K L) :
    (Modulus.one K).IsArtinMapFor L (full K L) := by
  obtain ⟨m,hr,hm⟩ := ram_level K L
  have he : m = Modulus.one K := by
    apply modulus_ext
    · change m.finitePart = ⊤
      by_contra hn
      obtain ⟨P,hP,hp⟩ := Ideal.exists_le_maximal _ hn
      let p : HeightOneSpectrum (𝓞 K) :=
        ⟨P,hP.isPrime,fun hP0 => m.finitePart_ne_bot (bot_unique (hp.trans hP0.le))⟩
      exact (hr.1 p).mp ((finiteExponent_pos_iff_dvd _ _).mpr
        (Ideal.dvd_iff_le.mpr hp)) (h.2.1 p)
    · change m.infinitePart = ∅
      apply Set.eq_empty_of_forall_notMem
      intro v hv
      exact (hr.2 v).mp hv (fun w _ => h.2.2.1.isUnramified w)
  rwa [he] at hm

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma unramified (he : DirichletCharKernel K L ≤ (Modulus.one K).conductorSubgroup) :
    (∀ p : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces K L := by
  have hf : (Modulus.one K).IsExtensionConductor L := by
    refine ⟨?_,fun n _ => (le_iff_dvd _ _).mp bot_le⟩
    intro m χ hχ
    let X : globalRayCharacters K := ⟨rayCharacterPullback m χ,⟨m,χ,rfl⟩⟩
    have hx : X ∈ DirichletCharKernel K L :=
      (NFTransport.trivial X m χ rfl).mpr ((DirichletChar.conorm_eq_one_iff m L χ).mp hχ)
    obtain ⟨ψ,hψ⟩ := he hx
    rw [conductor_eq_of_rayCharacterPullback_eq
      (show rayCharacterPullback m χ = rayCharacterPullback (Modulus.one K) ψ from hψ.symm)]
    exact conductor_dvd ψ
  constructor
  · intro p
    by_contra hp
    exact not_dvd p (dvd_extensionConductor_finitePart_of_ramified _ hf p hp)
  · constructor
    intro w
    let v := w.comap (algebraMap K L)
    have hv : v.IsUnramifiedIn L := by
      by_contra h
      exact mem_extensionConductor_infinitePart_of_ramified _ hf v h
    exact hv w rfl

end NumberField.NFHilbert
