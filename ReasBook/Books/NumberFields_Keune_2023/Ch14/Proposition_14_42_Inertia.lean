/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_119
public import NumberFields_Keune_2023.Ch13.Lemma_13_118

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors Pointwise IsMulCommutative
open IsDedekindDomain IntermediateField
namespace NumberField.NFChange
open ArtinAtModulus
universe u
set_option backward.isDefEq.respectTransparency false
variable {K M : Type u} [Field K] [Field M] [NumberField K] [NumberField M]
  [Algebra K M] [FiniteDimensional K M] (E F : IntermediateField K M)
  (hEF : E ⊔ F = ⊤) [IsAbelianGalois K E] [IsAbelianGalois F M]

include hEF in
lemma faithful (σ : Gal(M/F)) (he : AlgEquiv.restrictNormalHom E (σ.restrictScalars K) = 1) :
    σ = 1 := by
  suffices h : MulSemiringAction.toAlgAut Gal(M/F) K M σ = 1 by rwa [AlgEquiv.ext_iff] at h ⊢
  rw [← Subgroup.mem_bot,← fixingSubgroup_top,← hEF,fixingSubgroup_sup]
  refine ⟨fun x => ?_,σ.commutes⟩
  have e := AlgEquiv.restrictNormalHom_apply E (σ.restrictScalars K) x
  rw [he] at e
  exact e.symm

set_option maxHeartbeats 2000000 in
include hEF in
lemma induced_support (m : Modulus K) (hm : ContainsRamifiedPrimes m E) :
    ContainsRamifiedPrimes (m.induce F) M := by
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 F) (𝓞 M) := IsIntegralClosure.finite (𝓞 F) F M (𝓞 M)
  letI : FaithfulSMul (𝓞 K) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 E) K E
  letI : FaithfulSMul (𝓞 F) (𝓞 M) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 M) F M
  intro r hr
  by_contra hn
  let p := HeightOneSpectrum.under (𝓞 K) r
  letI : r.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  letI := p.isMaximal
  letI := r.isMaximal
  have hp : Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal := by
    by_contra h
    apply hn
    rw [Ideal.dvd_iff_le,Modulus.induce_finitePart,Ideal.map_le_iff_le_comap]
    exact Ideal.dvd_iff_le.mp (hm p h)
  apply hr
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro Q hQ hQr
  let S := Q.under (𝓞 E)
  letI : S.IsPrime := inferInstanceAs ((Q.under (𝓞 E)).IsPrime)
  letI : Q.LiesOver r.asIdeal := hQr
  letI : Q.LiesOver S := ⟨rfl⟩
  letI : Q.LiesOver p.asIdeal := Ideal.LiesOver.trans Q r.asIdeal p.asIdeal
  letI : S.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q S p.asIdeal
  have hS : Nat.card (S.inertia Gal(E/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) p.asIdeal S).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal S Gal(E/K)).trans
        (hp.ramificationIdx_eq_one (𝔓 := S) inferInstance))
  have hbot : Q.inertia Gal(M/F) = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    apply faithful E F hEF σ
    rw [← Subgroup.mem_bot,← Subgroup.eq_bot_of_card_eq _ hS]
    intro x
    change algebraMap (𝓞 E) (𝓞 M)
      (AlgEquiv.restrictNormalHom E (σ.restrictScalars K) • x - x) ∈ Q
    have he : algebraMap (𝓞 E) (𝓞 M) (AlgEquiv.restrictNormalHom E (σ.restrictScalars K) • x) =
        σ • algebraMap (𝓞 E) (𝓞 M) x := by
      apply RingOfIntegers.coe_injective
      exact AlgEquiv.restrictNormalHom_apply E (σ.restrictScalars K) (x:E)
    rw [map_sub,he]
    exact hσ _
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx r.asIdeal Q Gal(M/F),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/F)) r.asIdeal Q,hbot]
  simp
end NumberField.NFChange
