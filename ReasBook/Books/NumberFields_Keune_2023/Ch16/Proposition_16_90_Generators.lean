/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Pairing
public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Uniformizer

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

open LocalField

/-- Representatives for the two primary generators and the Gauss resolvent. -/
def g₃ : GaussianInt := 1 + ℓ^3
def g₄ : GaussianInt := 1 + ℓ^4
def rad : GaussianInt := 5 * g₃ ^ 2

lemma g₃_ne : g₃ ≠ 0 := by decide
lemma g₄_ne : g₄ ≠ 0 := by decide
lemma rad_ne : rad ≠ 0 := by decide
lemma sqrtd_ne : ι₄ ≠ 0 := by decide

lemma gen_unit (x : GaussianInt) (h : x.re % 2 ≠ x.im % 2) : x ∉ place.asIdeal :=
  fun hx => h ((lambda_dvd x).mp (Ideal.mem_span_singleton.mp hx))

lemma gen3_unit : g₃ ∉ place.asIdeal := gen_unit _ (by decide)
lemma gen4_unit : g₄ ∉ place.asIdeal := gen_unit _ (by decide)
lemma i_unit : ι₄ ∉ place.asIdeal := gen_unit _ (by decide)
lemma rad_unit : rad ∉ place.asIdeal := gen_unit _ (by decide)

lemma outside_ne {x : GaussianInt} (hx : x ∉ place.asIdeal) : x ≠ 0 :=
  fun he => hx (he.symm ▸ place.asIdeal.zero_mem)

lemma at_unit {x : GaussianInt} (hx : x ∉ place.asIdeal) :
    Λv (uOf x : LambdaField) = 1 := by
  rw [coe_uOf (outside_ne hx),emb_val]
  exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hx

lemma at_unit_zero {x : GaussianInt} (hx : x ∉ place.asIdeal) :
    LocalField.valuation LambdaField (uOf x) = 0 := by
  rw [LocalField.valuation_eq_zero_iff,Valuation.mem_unitGroup_iff]
  exact (ValuativeRel.isEquiv Λv (ValuativeRel.valuation LambdaField)).eq_one_iff_eq_one.mp
    (at_unit hx)

set_option maxHeartbeats 1200000 in
lemma at_lambda : LocalField.valuation LambdaField (uOf ℓ) = 1 := by
  obtain ⟨π,hπ⟩ := NFArtin.uniformizer LambdaField
  have hv : Λv (uOf ℓ : LambdaField) = Λv (π : LambdaField) := by
    rw [coe_uOf lambda_ne_zero,lambda_value,NFTame.uniformizer_value Λv value_surjective π hπ]
  have he := (ValuativeRel.isEquiv Λv (ValuativeRel.valuation LambdaField)).eq_iff.mp hv
  rw [LocalField.valuation_def,he]
  exact hπ

end GaussianInt.Quartic
