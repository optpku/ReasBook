/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Transfer
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open MulAction Ideal _root_.IntermediateField
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
lemma degree_at [IsGalois K L] (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    Nat.card (stabilizer Gal(L/K) Q) = Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) := by
  letI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  let p := Q.under (𝓞 K)
  letI : p.IsMaximal := Ideal.IsMaximal.under _ _
  rw [Ideal.card_stabilizer_eq p Q (G := Gal(L/K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx p Q Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(L/K)]

set_option maxHeartbeats 1800000 in
lemma degree_tower (K : Type u) [Field K] [NumberField K]
    {L E : Type u} [Field L] [NumberField L] [Field E] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [FiniteDimensional K L] [FiniteDimensional L E] [FiniteDimensional K E]
    [IsGalois K L] [IsGalois L E]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver P] :
    Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) =
      Nat.card (stabilizer Gal(L/K) P) * Nat.card (stabilizer Gal(E/L) Q) := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 L) (𝓞 E) := IsIntegralClosure.finite (𝓞 L) L E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  letI : FaithfulSMul (𝓞 L) (𝓞 E) := FaithfulSMul.of_field_isFractionRing _ _ L E
  letI : FaithfulSMul (𝓞 K) (𝓞 E) := FaithfulSMul.of_field_isFractionRing _ _ K E
  rw [degree_at,degree_at,Ideal.ramificationIdx_tower (R := 𝓞 K) P Q,
    Ideal.inertiaDeg_tower (R := 𝓞 K) P Q]
  ac_rfl

set_option maxHeartbeats 1800000 in
lemma compare {E V : Type u} [Field E] [NumberField E] [Field V] [NumberField V]
    [Algebra K V] [Algebra V E] [Algebra K E] [Algebra L E] [IsScalarTower K V E] [IsScalarTower K L E]
    [FiniteDimensional K V] [FiniteDimensional K E] [FiniteDimensional L E] [FiniteDimensional V E]
    [IsGalois K L] [IsGalois L E] [IsGalois K V] [IsGalois V E]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (R : Ideal (𝓞 V)) [R.IsMaximal]
    (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver P] [Q.LiesOver R]
    (hs : stabilizer Gal(E/V) Q = ⊥) :
    Nat.card (stabilizer Gal(L/K) P) ≤ finrank K V := by
  have hh := (degree_tower K P Q).symm.trans (degree_tower K R Q)
  rw [hs,Subgroup.card_bot,mul_one] at hh
  refine (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (hh.le.trans ?_)
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_le_card_of_injective _ (stabilizer Gal(V/K) R).subtype_injective

end NumberField.NFSplit
