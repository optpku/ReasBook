/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section

open scoped WithZero

universe u

namespace Valuation

variable {F : Type u} [Field F]

variable (v : Valuation F ℤᵐ⁰)

def tameUnit (a b : Fˣ) : Fˣ :=
  (-1 : Fˣ) ^ (WithZero.log (v (a : F)) * WithZero.log (v (b : F))) *
    b ^ (-(WithZero.log (v (a : F)))) * a ^ (WithZero.log (v (b : F)))

theorem coe_tameUnit (a b : Fˣ) :
    (tameUnit v a b : F) =
      (-1 : F) ^ (WithZero.log (v (a : F)) * WithZero.log (v (b : F))) *
        (b : F) ^ (-(WithZero.log (v (a : F)))) * (a : F) ^ (WithZero.log (v (b : F))) := by
  simp [tameUnit]

theorem tameUnit_mem_unitGroup (a b : Fˣ) : tameUnit v a b ∈ v.valuationSubring.unitGroup := by
  rw [v.mem_unitGroup_iff]
  have hn := (v.ne_zero_iff).mpr (tameUnit v a b).ne_zero
  have hz : WithZero.log (v (tameUnit v a b : F)) = 0 := by
    have h (c d : Fˣ) :
        WithZero.log (v ((c * d : Fˣ) : F)) =
        WithZero.log (v (c : F)) + WithZero.log (v (d : F)) := by
      rw [Units.val_mul, map_mul, WithZero.log_mul ((v.ne_zero_iff).mpr c.ne_zero)
        ((v.ne_zero_iff).mpr d.ne_zero)]
    rw [tameUnit, h, h]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one,
      map_zpow₀, v.map_neg, map_one, one_zpow, WithZero.log_one, zero_add,
      WithZero.log_zpow, zsmul_eq_mul, Int.cast_id, neg_mul]
    rw [mul_comm (WithZero.log (v (b : F))), neg_add_cancel]
  rw [← WithZero.exp_log hn, hz, WithZero.exp_zero]

def tameSymbol : Fˣ → Fˣ → (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  fun a b ↦
    v.valuationSubring.unitGroupToResidueFieldUnits ⟨tameUnit v a b, tameUnit_mem_unitGroup v a b⟩

theorem tameSymbol_apply (a b : Fˣ) :
    tameSymbol v a b =
      v.valuationSubring.unitGroupToResidueFieldUnits
        ⟨tameUnit v a b, tameUnit_mem_unitGroup v a b⟩ := rfl

theorem coe_tameSymbol (a b : Fˣ) :
    ((tameSymbol v a b : (IsLocalRing.ResidueField v.valuationSubring)ˣ) :
        IsLocalRing.ResidueField v.valuationSubring) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal v.valuationSubring)
        ((v.valuationSubring.unitGroupMulEquiv
            ⟨tameUnit v a b, tameUnit_mem_unitGroup v a b⟩ : (v.valuationSubring)ˣ) :
          v.valuationSubring) := rfl

end Valuation
