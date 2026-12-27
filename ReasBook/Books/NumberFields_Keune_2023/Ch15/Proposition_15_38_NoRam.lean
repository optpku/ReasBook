/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Corollary_15_25
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_NthRootSUnits
public import NumberFields_Keune_2023.Ch14.Proposition_14_42_Inertia

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors Pointwise IsMulCommutative
open IsDedekindDomain IntermediateField
namespace NumberField.NFSKummer
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1900000 in
lemma fixed_by_inertia (p : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver p.asIdeal] (σ : Gal(L/K)) (hσ : σ ∈ Q.inertia Gal(L/K))
    (E : IntermediateField K L) (h : Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal) :
    ∀ a : E, σ (a:L) = a := by
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : FaithfulSMul (𝓞 K) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 E) K E
  letI := p.isMaximal
  let T := Q.under (𝓞 E)
  letI : T.IsPrime := inferInstanceAs ((Q.under (𝓞 E)).IsPrime)
  letI : Q.LiesOver T := ⟨rfl⟩
  letI : T.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q T p.asIdeal
  have hc : Nat.card (T.inertia Gal(E/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) p.asIdeal T).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal T Gal(E/K)).trans
        (h.ramificationIdx_eq_one (𝔓 := T) inferInstance))
  have hfix : AlgEquiv.restrictNormalHom E σ = 1 := by
    rw [← Subgroup.mem_bot,← Subgroup.eq_bot_of_card_eq _ hc]
    intro x
    change algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E σ • x - x) ∈ Q
    have he : algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E σ • x) =
        σ • algebraMap (𝓞 E) (𝓞 L) x := by
      apply RingOfIntegers.coe_injective
      exact AlgEquiv.restrictNormalHom_apply E σ (x:E)
    rw [map_sub,he]
    exact hσ _
  intro a
  have e := AlgEquiv.restrictNormalHom_apply E σ a
  rw [hfix] at e
  exact e.symm

set_option maxHeartbeats 1900000 in
lemma no_ram {n : ℕ} (hζ : (primitiveRoots n K).Nonempty)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hL : IsNthRootSUnitsExtension n S L)
    (hd : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (p : HeightOneSpectrum (𝓞 K)) (hp : p ∉ S) :
    Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI := p.isMaximal
  have hn : p.valuation K (n:K) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K),p.valuation_of_algebraMap]
    exact (p.intValuation_eq_one_iff_mem_primeCompl _).mpr (fun h => hp (hd p h))
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro Q hQ hQp
  letI : Q.LiesOver p.asIdeal := hQp
  have hbot : Q.inertia Gal(L/K) = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hL.adjoin_eq_top)
    rintro x ⟨a,hx⟩
    let E := IntermediateField.adjoin K ({x} : Set L)
    let b : E := ⟨x,mem_adjoin_simple_self K x⟩
    have hb : b ^ n = algebraMap K E (a.val : K) := Subtype.ext hx
    have hgen : IntermediateField.adjoin K ({b} : Set E) = ⊤ := by
      apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map,Set.image_singleton]
      exact (IntermediateField.lift_top K E).symm
    have hu := isUnramifiedIn_adjoin_nthRoot_unit hζ a.val p (a.property p hp) hn b hb hgen
    exact fixed_by_inertia p Q σ hσ E hu b
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(L/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal Q,hbot]
  simp

end NumberField.NFSKummer
