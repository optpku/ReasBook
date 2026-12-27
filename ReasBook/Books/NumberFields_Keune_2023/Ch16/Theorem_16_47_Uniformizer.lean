/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Uniformizers
public import NumberFields_Keune_2023.Ch16.Definition_16_44

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open NFArtin
local notation "v₀" => ValuativeRel.valuation

/-- The canonical uniformizer has logarithm -1 for any compatible,
surjective integer-valued valuation. Surjectivity rules out a rescaling. -/
lemma uniformizer_value (v : Valuation F ℤᵐ⁰) [v.Compatible] (hv : Function.Surjective v)
    (π : Fˣ) (hπ : valuation F π = 1) :
    v (π:F) = WithZero.exp (-1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have he : e (v₀ F (π:F)) = WithZero.exp (-1 : ℤ) := by
    change -WithZero.log (e (v₀ F (π:F))) = 1 at hπ
    have h0 : e (v₀ F (π:F)) ≠ 0 := by simp [e]
    have hh : WithZero.log (e (v₀ F (π:F))) = -1 := by omega
    rw [← hh,WithZero.exp_log h0]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero,WithZero.exp_lt_exp]; decide
  have hmax (x : ℤᵐ⁰) (hx : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
    apply (WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero)).mp
    rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]; exact hx
  have h := ValuativeRel.isEquiv v (v₀ F)
  apply le_antisymm
  · apply hmax
    rw [h.lt_one_iff_lt_one,← e.strictMono.lt_iff_lt,he,map_one]
    exact hlt
  · obtain ⟨x,hx⟩ := hv (WithZero.exp (-1 : ℤ))
    rw [← hx,h,← e.strictMono.le_iff_le,he]
    apply hmax
    rw [← map_one e,e.strictMono.lt_iff_lt,← h.lt_one_iff_lt_one,hx]
    exact hlt

lemma unit_part (v : Valuation F ℤᵐ⁰) (π : Fˣ) (hπ : v (π : F) = WithZero.exp (-1 : ℤ))
    (a : Fˣ) : ∃ u : v.valuationSubring.unitGroup,
      (u:Fˣ) = a * π ^ WithZero.log (v (a:F)) := by
  let l := WithZero.log (v (a:F))
  refine ⟨⟨a * π ^ l,?_⟩,rfl⟩
  rw [v.mem_unitGroup_iff,Units.val_mul,Units.val_zpow_eq_zpow_val,map_mul,
    map_zpow₀,hπ,← WithZero.exp_zsmul,zsmul_eq_mul,Int.cast_id,mul_neg_one,
    WithZero.exp_neg]
  unfold l
  rw [WithZero.exp_log ((v.ne_zero_iff).mpr a.ne_zero),
    mul_inv_cancel₀ ((v.ne_zero_iff).mpr a.ne_zero)]

end LocalField.NFTame
