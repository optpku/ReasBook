/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Prime
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.LocalField.Basic

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

open IsLocalRing
open scoped Topology
open Filter

abbrev Base := FractionRing GaussianInt
abbrev LambdaField := place.adicCompletion Base
abbrev Λv : Valuation LambdaField ℤᵐ⁰ := Valued.v
abbrev ΛO := place.adicCompletionIntegers Base
abbrev emb : GaussianInt →+* LambdaField := algebraMap GaussianInt LambdaField

lemma emb_val (a : GaussianInt) : Λv (emb a) = place.intValuation a := by
  rw [emb,IsScalarTower.algebraMap_apply GaussianInt Base LambdaField]
  exact (place.valuedAdicCompletion_eq_valuation' _).trans
    (place.valuation_of_algebraMap (K := Base) a)

lemma emb_injective : Function.Injective emb := by
  intro a b hab
  have he : Λv (emb (a-b)) = 0 := by rw [map_sub,hab,sub_self,map_zero]
  rw [emb_val] at he
  by_contra h
  exact place.intValuation_ne_zero _ (sub_ne_zero.mpr h) he

lemma fraction_value (x : Base) :
    Λv (algebraMap Base LambdaField x) = place.valuation Base x :=
  place.valuedAdicCompletion_eq_valuation' x

lemma lambda_value : Λv (emb ℓ) = WithZero.exp (-1 : ℤ) :=
  (emb_val ℓ).trans (place.intValuation_singleton lambda_ne_zero rfl)

lemma value_surjective : Function.Surjective Λv := place.valuedAdicCompletion_surjective Base

/-- Approximate integral elements of the completion by Gaussian integers,
first in the fraction field and then at residue precision. -/
lemma representative (x : ΛO) :
    ∃ a : GaussianInt, residue ΛO (algebraMap GaussianInt ΛO a) = residue ΛO x := by
  let B := {y : LambdaField | Λv.restrict (y - (x : LambdaField)) < 1}
  have hB : B ∈ 𝓝 (x : LambdaField) := Valued.mem_nhds.mpr ⟨1, Set.Subset.rfl⟩
  have hopen : IsOpen (ΛO : Set LambdaField) := Valued.isOpen_valuationSubring LambdaField
  obtain ⟨y,hyB,hyO⟩ := (place.denseRange_algebraMap Base).mem_nhds
    (inter_mem hB (hopen.mem_nhds x.property))
  have hyO' : place.valuation Base y ≤ 1 := by
    change Λv (algebraMap Base LambdaField y) ≤ 1 at hyO
    rwa [fraction_value] at hyO
  obtain ⟨a,ha⟩ := place.exists_valuation_sub_lt_of_integer hyO' 1
  have ha' : Λv (emb a - algebraMap Base LambdaField y) < 1 := by
    rw [emb,IsScalarTower.algebraMap_apply GaussianInt Base LambdaField,
      ← map_sub,fraction_value]
    exact ha
  have hy' : Λv (algebraMap Base LambdaField y - (x:LambdaField)) < 1 := by
    change Λv.restrict (algebraMap Base LambdaField y - (x:LambdaField)) < 1 at hyB
    rw [← map_one Λv.restrict] at hyB
    simpa only [map_one] using Λv.restrict_lt_iff.mp hyB
  refine ⟨a,Ideal.Quotient.eq.mpr ?_⟩
  apply (Valuation.mem_maximalIdeal_iff LambdaField Λv).mpr
  change Λv (emb a - (x:LambdaField)) < 1
  rw [← sub_add_sub_cancel (emb a) (algebraMap Base LambdaField y) (x:LambdaField)]
  exact (Λv.map_add _ _).trans_lt (max_lt ha' hy')

lemma integer_zero (a : GaussianInt) :
    residue ΛO (algebraMap GaussianInt ΛO a) = 0 ↔ ℓ ∣ a := by
  change Ideal.Quotient.mk (maximalIdeal ΛO) _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine (Valuation.mem_maximalIdeal_iff _ Λv).trans ?_
  change Λv (emb a) < 1 ↔ _
  rw [emb_val,place.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton

lemma residue_two : Nat.card (ResidueField ΛO) = 2 := by
  let f : Bool → ResidueField ΛO := fun b => if b then 1 else 0
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      cases a <;> cases b <;> simp_all [f]
    · intro y
      obtain ⟨x,rfl⟩ := residue_surjective y
      obtain ⟨a,ha⟩ := representative x
      rcases residue_cases a with h|h
      · exact ⟨false, ((integer_zero a).mpr h).symm.trans ha⟩
      · have hh := (integer_zero (a-1)).mpr h
        rw [map_sub,map_sub,map_one,map_one,sub_eq_zero] at hh
        exact ⟨true,hh.symm.trans ha⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

end GaussianInt.Quartic
