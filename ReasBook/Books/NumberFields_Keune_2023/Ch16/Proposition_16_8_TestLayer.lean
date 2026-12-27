/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Reduction
public import NumberFields_Keune_2023.Ch11.Corollary_11_21_Frobenius
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArtin
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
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
lemma cyclotomic_degree [IsAbelianGalois F E]
    (n : ℕ) (hn : 0 < n) (m : ℕ) [NeZero m] (hm : m = Nat.card 𝓀₁ ^ n - 1)
    [IsCyclotomicExtension {m} F E] (hu : IsUnit (m : 𝒜)) :
    IsUnramified F E ∧ finrank F E = n := by
  letI : IsDiscreteValuationRing 𝒜 := inferInstanceAs (IsDiscreteValuationRing (v₀ F).integer)
  letI : IsDiscreteValuationRing ℬ := inferInstanceAs (IsDiscreteValuationRing (v₀ E).integer)
  letI : IsFractionRing 𝒜 F := inferInstanceAs (IsFractionRing (v₀ F).integer F)
  letI : IsFractionRing ℬ E := inferInstanceAs (IsFractionRing (v₀ E).integer E)
  letI : Module.IsTorsionFree 𝒜 ℬ := inferInstanceAs (Module.IsTorsionFree (v₀ F).integer (v₀ E).integer)
  letI : Module.Finite 𝒜 ℬ := NumberField.LocalField.moduleFinite_canonical_integer
  letI : Finite 𝓀₁ := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite 𝓀₂ := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  obtain ⟨he,x,hx,hg⟩ := NFLift.cyclo 𝒜 ℬ F E m hu
  have hef := NFLift.ef 𝒜 ℬ F E
  rw [he,one_mul] at hef
  refine ⟨unramified_iff.mpr hef,?_⟩
  have hm' : IsUnit (m : ℬ) := by simpa using hu.map (algebraMap 𝒜 ℬ)
  have hr := NFLift.reduce_root hm' hx
  rw [hm] at hr
  exact hef.symm.trans (NFLift.residue_degree 𝓀₁ 𝓀₂ n hn (residue ℬ x) hr
    (NFLift.reduce_gen 𝒜 ℬ hg))

set_option maxHeartbeats 2000000 in
/-- An unramified test extension of arbitrary positive degree, in the
chosen algebraically closed overfield. This works in either characteristic. -/
lemma test_layer (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Ω : Type v) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsIntegral F Ω]
    (n : ℕ) (hn : 0 < n) :
    ∃ (U : IntermediateField F Ω) (d : FiniteDimensional F U)
      (g : IsAbelianGalois F U) (v : ValuativeRel U) (t : TopologicalSpace U),
      letI := d
      letI := g
      letI := v
      letI := t
      IsNonarchimedeanLocalField U ∧ IsUnramified F U ∧ finrank F U = n := by
  let A := (v₀ F).valuationSubring
  let k := ResidueField A
  letI : Finite k := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Fintype k := Fintype.ofFinite _
  let q := Nat.card k
  let m := q ^ n - 1
  have hq : 1 < q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hp := one_lt_pow₀ hq hn.ne'
  letI : NeZero m := ⟨Nat.sub_ne_zero_of_lt hp⟩
  have hu : IsUnit (m : A) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast,Nat.cast_sub hp.le,Nat.cast_pow,show q = Fintype.card k from Nat.card_eq_fintype_card,
      FiniteField.cast_card_eq_zero,zero_pow hn.ne',Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  letI : NeZero (m : F) := ⟨(show IsUnit (m : F) by simpa using hu.map (algebraMap A F)).ne_zero⟩
  letI : NeZero (m : Ω) := by simpa using ‹NeZero (m : F)›.of_injective (algebraMap F Ω).injective
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  let U := IntermediateField.adjoin F {ζ}
  letI : IsCyclotomicExtension {m} F U := hζ.intermediateField_adjoin_isCyclotomicExtension F
  letI : FiniteDimensional F U := IsCyclotomicExtension.finiteDimensional {m} F U
  letI : IsAbelianGalois F U := IsCyclotomicExtension.isAbelianGalois {m} F U
  obtain ⟨v,t,hl,he⟩ := extend F U
  exact ⟨U,inferInstance,inferInstance,v,t,hl,cyclotomic_degree (E := U) n hn m rfl hu⟩

end LocalField.NFArtin
