/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_23_ResidueLift

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFUnitNorm
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]

open NFArtin

lemma norm_pow (a : Fˣ) : a ^ finrank F E ∈ Algebra.normGroup F E := by
  refine ⟨Units.map (algebraMap F E).toMonoidHom a, Units.ext ?_⟩
  change Algebra.norm F (algebraMap F E (a : F)) = ↑(a ^ finrank F E)
  rw [Algebra.norm_algebraMap,Units.val_pow_eq_pow_val]

variable [IsGalois F E]

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma units_le (h : IsUnramified F E) :
    (v₀ F).valuationSubring.unitGroup ≤ Algebra.normGroup F E := by
  intro a ha
  rw [Valuation.mem_unitGroup_iff] at ha
  let u : (v₀ F).valuationSubring := ⟨(a : F),ha.le⟩
  have hu : IsUnit u := by
    by_contra hc
    exact ha.not_lt ((Valuation.Integer.not_isUnit_iff_valuation_lt_one
      (v := v₀ F) (x := (⟨(a : F),ha.le⟩ : (v₀ F).integer))).mp hc)
  obtain ⟨x,hx⟩ := unit_norm h u hu
  have hx0 : (x : E) ≠ 0 := by
    intro he
    rw [he,Algebra.norm_zero] at hx
    exact a.ne_zero hx.symm
  exact ⟨Units.mk0 (x : E) hx0, Units.ext hx⟩

set_option maxHeartbeats 2000000 in
lemma decompose (h : IsUnramified F E) (a : Fˣ) (ha : a ∈ Algebra.normGroup F E) :
    ∃ u ∈ (v₀ F).valuationSubring.unitGroup, ∃ v : Fˣ, u * v ^ finrank F E = a := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨π,hπ⟩ := uniformizer F
  let v := π ^ valuation E x
  let b := Units.map (Algebra.norm F) x
  refine ⟨b / v ^ finrank F E,?_,v,div_mul_cancel _ _⟩
  apply (valuation_eq_zero_iff F _).mp
  have h0 := congrArg (valuation F) (div_mul_cancel b (v ^ finrank F E))
  rw [valuation_mul,← zpow_natCast,valuation_zpow,show valuation F v = valuation E x from
    by rw [show v = π ^ valuation E x from rfl,valuation_zpow,hπ,mul_one],
    show valuation F b = (finrank F E : ℤ) * valuation E x from
      by rw [show b = Units.map (Algebra.norm F) x from rfl,norm_valuation,
        unramified_iff.mp h]] at h0
  rw [← zpow_natCast]
  exact add_right_cancel (h0.trans (zero_add _).symm)

end LocalField.NFUnitNorm
