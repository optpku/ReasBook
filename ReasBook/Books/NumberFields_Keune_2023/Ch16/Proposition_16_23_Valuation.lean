/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_TestLayer
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Uniformizers
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFUnitNorm
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation

open IsNonarchimedeanLocalField IsDedekindDomain
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def normalized : Valuation K ℤᵐ⁰ :=
  let e := valueGroupWithZeroIsoInt K
  let f : ValuativeRel.ValueGroupWithZero K →*₀ ℤᵐ⁰ :=
    { e.toMonoidHom with map_zero' := map_zero e }
  Valuation.map f e.strictMono.monotone (v₀ K)

lemma surj : Function.Surjective (normalized K) :=
  (valueGroupWithZeroIsoInt K).surjective.comp ValuativeRel.valuation_surjective

lemma le_one {x : K} : normalized K x ≤ 1 ↔ v₀ K x ≤ 1 := by
  let e := valueGroupWithZeroIsoInt K
  change e (v₀ K x) ≤ 1 ↔ _
  rw [← map_one e, e.strictMono.le_iff_le]

set_option maxHeartbeats 2000000 in
lemma valuation_preserved {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (σ : K ≃+* K) (x : K) :
    normalized K (σ x) = normalized K x := by
  have he : (normalized K).comap σ.toRingHom = normalized K := by
    have hs : Function.Surjective ((normalized K).comap σ.toRingHom) := by
      intro r
      obtain ⟨z,hz⟩ := surj K r
      exact ⟨σ.symm z,by change normalized K (σ (σ.symm z)) = r; rw [σ.apply_symm_apply,hz]⟩
    refine NFLift.normalized _ _ ?_ hs (surj K)
    rw [Valuation.isEquiv_iff_val_le_one]
    intro y
    change normalized K (σ y) ≤ 1 ↔ _
    rw [le_one,le_one]
    exact ⟨fun h => by simpa using NFArtin.bounded_image σ.symm.toRingHom h,
      fun h => NFArtin.bounded_image σ.toRingHom h⟩
  exact DFunLike.congr_fun he x

set_option maxHeartbeats 2000000 in
lemma canonical [IsDiscreteValuationRing (v₀ K).valuationSubring]
    [IsFractionRing (v₀ K).valuationSubring K] :
    (IsDiscreteValuationRing.maximalIdeal (v₀ K).valuationSubring).valuation K =
      normalized K := by
  refine NFLift.normalized _ _ (Valuation.isEquiv_iff_val_le_one.mpr ?_)
    (HeightOneSpectrum.valuation_surjective _ _) (surj K)
  intro x
  rw [le_one]
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    exact y.property
  · intro hx
    exact HeightOneSpectrum.valuation_le_one _ (⟨x,hx⟩ : (v₀ K).valuationSubring)

variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]
open scoped Pointwise
local notation "𝒜" => Valuation.valuationSubring (ValuativeRel.valuation F)
local notation "ℬ" => Valuation.valuationSubring (ValuativeRel.valuation E)
local notation "𝒟" => ValuationSubring.decompositionSubgroup F ℬ
local notation "𝓀₁" => IsLocalRing.ResidueField 𝒜
local notation "𝓀₂" => IsLocalRing.ResidueField ℬ

set_option maxHeartbeats 2000000 in
/-- The norm on units acts on the normalized valuation by the residue degree. -/
lemma norm_valuation [IsGalois F E] (x : Eˣ) :
    valuation F (Units.map (Algebra.norm F) x) =
      (finrank 𝓀₁ 𝓀₂ : ℤ) * valuation E x := by
  letI : IsDiscreteValuationRing 𝒜 := inferInstanceAs (IsDiscreteValuationRing (v₀ F).integer)
  letI : IsDiscreteValuationRing ℬ := inferInstanceAs (IsDiscreteValuationRing (v₀ E).integer)
  letI : IsFractionRing 𝒜 F := inferInstanceAs (IsFractionRing (v₀ F).integer F)
  letI : IsFractionRing ℬ E := inferInstanceAs (IsFractionRing (v₀ E).integer E)
  letI : Module.IsTorsionFree 𝒜 ℬ := inferInstanceAs (Module.IsTorsionFree (v₀ F).integer (v₀ E).integer)
  letI : Module.Finite 𝒜 ℬ := NumberField.LocalField.moduleFinite_canonical_integer
  letI : Finite 𝓀₁ := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite 𝓀₂ := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  let e := (maximalIdeal ℬ).ramificationIdx 𝒜
  have hef : e * finrank 𝓀₁ 𝓀₂ = finrank F E := NFLift.ef 𝒜 ℬ F E
  have he : e ≠ 0 := by
    intro h
    rw [h,zero_mul] at hef
    exact finrank_pos.ne hef
  have hv := NFLift.power 𝒜 ℬ F E (Algebra.norm F (x:E))
  rw [canonical E,canonical F,Algebra.norm_eq_prod_automorphisms,map_prod] at hv
  simp_rw [show ∀ σ : Gal(E/F), normalized E (σ x) = normalized E x from
    fun σ => valuation_preserved σ.toRingEquiv x,Finset.prod_const,Finset.card_univ,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,← hef] at hv
  have hlog := congrArg WithZero.log hv
  rw [WithZero.log_pow,WithZero.log_pow,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul] at hlog
  change -(WithZero.log (normalized F (Algebra.norm F (x : E)))) =
    (finrank 𝓀₁ 𝓀₂ : ℤ) * -(WithZero.log (normalized E x))
  rw [mul_neg, neg_inj]
  apply mul_left_cancel₀ (show (e : ℤ) ≠ 0 by exact_mod_cast he)
  rw [← mul_assoc]
  exact hlog.symm

end LocalField.NFUnitNorm
