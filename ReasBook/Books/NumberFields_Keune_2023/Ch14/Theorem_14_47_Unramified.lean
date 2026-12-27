/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Compositum

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable {V : Type u} [Field V] [NumberField V] [Algebra K V] [FiniteDimensional K V]
  [IsAbelianGalois K V] [Algebra L V] [IsScalarTower K L V] [IsAbelianGalois K L]
  [FiniteDimensional L V]

set_option maxHeartbeats 2000000 in
lemma inertia_restrict (p : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 V))
    [Q.IsPrime] [Q.LiesOver p.asIdeal] (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (σ : Gal(V/K)) (hσ : σ ∈ Q.inertia Gal(V/K)) : AlgEquiv.restrictNormalHom L σ = 1 := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI := p.isMaximal
  let S := Q.under (𝓞 L)
  letI : S.IsPrime := inferInstanceAs ((Q.under (𝓞 L)).IsPrime)
  letI : Q.LiesOver S := ⟨rfl⟩
  letI : S.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q S p.asIdeal
  have hS : Nat.card (S.inertia Gal(L/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal S).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal S Gal(L/K)).trans
        (hp.ramificationIdx_eq_one (𝔓 := S) inferInstance))
  rw [← Subgroup.mem_bot,← Subgroup.eq_bot_of_card_eq _ hS]
  intro x
  change algebraMap (𝓞 L) (𝓞 V) (AlgEquiv.restrictNormalHom L σ • x - x) ∈ Q
  have he : algebraMap (𝓞 L) (𝓞 V) (AlgEquiv.restrictNormalHom L σ • x) =
      σ • algebraMap (𝓞 L) (𝓞 V) x := by
    apply RingOfIntegers.coe_injective
    exact σ.restrictNormal_commutes L (x:L)
  rw [map_sub,he]
  exact hσ _

set_option maxHeartbeats 2000000 in
lemma good_prime (A : IntermediateField K V) [IsAbelianGalois K A]
    (ht : A ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤)
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (ha : Algebra.IsUnramifiedIn (𝓞 A) p.asIdeal) : Algebra.IsUnramifiedIn (𝓞 V) p.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 V) := IsIntegralClosure.finite (𝓞 K) K V (𝓞 V)
  letI : FaithfulSMul (𝓞 K) (𝓞 V) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 V) K V
  letI := p.isMaximal
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro Q hQ h
  letI : Q.LiesOver p.asIdeal := h
  have hbot : Q.inertia Gal(V/K) = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    exact Subgroup.mem_bot.mpr (detect A ht σ
      (inertia_restrict p Q ha σ hσ) (inertia_restrict p Q hp σ hσ))
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(V/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(V/K)) p.asIdeal Q,hbot]
  simp
end NumberField.NFReciprocity
