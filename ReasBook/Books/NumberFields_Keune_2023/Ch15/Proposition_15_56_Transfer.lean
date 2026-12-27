/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Test

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFHasse NFChange NFExist NFReciprocity
variable [FiniteDimensional K L] [IsAbelianGalois K L]
  {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra K F] [Algebra K E] [Algebra F E] [Algebra L E]
  [IsScalarTower K F E] [IsScalarTower K L E] [FiniteDimensional K F] [FiniteDimensional F E]
  [IsAbelianGalois F E]

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- Apply norm compatibility to every character of the lower Galois group.
The modulus used to evaluate an individual character can be smaller than
the common level used to compare the two Artin maps. -/
lemma transfer (m : Modulus K) (hm : m.IsRepresentableModulo L)
    (res : Gal(E/F) →* Gal(L/K))
    (hres : ∀ σ, res σ = AlgEquiv.restrictNormalHom L (σ.restrictScalars K))
    (hi : Function.Injective res)
    (hn : 1 < finrank F E) (hζ : (primitiveRoots (finrank F E) F).Nonempty)
    (R : Set (HeightOneSpectrum (𝓞 F))) (V : Set (InfinitePlace F))
    (hp : ∀ χ ∈ DirichletChar.conormKernel m L, ∀ p ∈ R,
      (DirichletChar.conorm _ F (primitiveCharacter χ)).IsTrivialAtPrime p.asIdeal)
    (hv : ∀ v ∈ V, v ∉ (m.induce F).infinitePart) :
    vanishing E (finrank F E) R V := by
  obtain ⟨r,_,hr⟩ := ram_level K L
  let d := r ⊔ m
  have hd := NFCharacter.lift_level (show r ≤ d from le_sup_left) hr
  obtain ⟨w,hw⟩ := lift_artin (F := F) (M := E) d hd.1.1
  refine ⟨w ⊔ m.induce F,?_⟩
  intro s hs e he a ha
  apply hi
  rw [map_one]
  by_contra h
  obtain ⟨ξ,hξ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(L/K) ℂ h
  apply hξ
  obtain ⟨χ,hχ,heval⟩ := representative hm (show m ≤ d from le_sup_right) hd ξ
  have hcm : (conductor χ).induce F ≤ m.induce F :=
    NFCharacter.induce_le_of_le ((le_iff_dvd _ _).mpr (conductor_dvd χ))
  let f := (ξ.comp res).comp ((full F E).comp (divisor s))
  refine local_test hn hζ s e he R V _ (DirichletChar.conorm _ F (primitiveCharacter χ))
    (fun p h => hs p (h.trans (hcm.trans le_sup_right).1)) (hp χ hχ)
    (fun v hv' h => hv v hv' (hcm.2 h)) f ?_ ?_ a ha
  · intro b
    change (ξ.comp res) (full F E (divisor s b)) ^ finrank F E = _
    rw [← map_pow,← IsGalois.card_aut_eq_finrank,pow_card_eq_one',map_one]
  · intro b J hJ
    obtain ⟨hc,hh⟩ := hw (divisor s b) (coprime_divisor w s (fun p h =>
      hs p (h.trans (show w ≤ w ⊔ m.induce F from le_sup_left).1)) b)
    change ξ (res (full F E (divisor s b))) = _
    rw [hres,← hh]
    exact heval ⟨_,hc⟩ ((conductor χ).normHom F J) (congrArg (relNorm K F) hJ)

end NumberField.NFSplit
