/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_35_HilbertSymbol
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

noncomputable section

open ComplexOrder

namespace HilbertSymbol

def realArtinMap (α : ℝˣ) : ℂ ≃ₐ[ℝ] ℂ := if 0 < (α : ℝ) then 1 else Complex.conjAe

/-- The positive branch of the local Artin map `ϑ_ℝ^(ℂ)`: for `α > 0` it is the identity of
`ℂ` over `ℝ`. -/
theorem realArtinMap_of_pos (α : ℝˣ) (h : 0 < (α : ℝ)) : realArtinMap α = 1 := if_pos h

/-- The negative branch of the local Artin map `ϑ_ℝ^(ℂ)`: for `α < 0` it is complex conjugation
`Complex.conjAe`. -/
theorem realArtinMap_of_neg (α : ℝˣ) (h : (α : ℝ) < 0) : realArtinMap α = Complex.conjAe := if_neg (not_lt_of_gt h)

/-- The quadratic Hilbert symbol `(α, β)_2 = ϑ_ℝ^(ℂ)(α)(√β) / √β` on `ℝ`, built from the local
Artin map `realArtinMap` with its sign case split and from the chosen square root
`Complex.sqrt` of `β`. -/
def realQuadratic : HilbertSymbol ℝ ℂ 2 where
  toFun := fun α β ↦ realArtinMap α (Complex.sqrt ((β : ℝ) : ℂ)) / Complex.sqrt ((β : ℝ) : ℂ)
  artin := realArtinMap
  root := fun β ↦ Complex.sqrt ((β : ℝ) : ℂ)
  root_pow := fun β ↦ Complex.cpow_ofNat_inv_pow ((β : ℝ) : ℂ) 2
  toFun_eq := fun _ _ ↦ rfl

theorem complex_toFun_eq_one (n : ℕ) (hn : 0 < n) (S : HilbertSymbol ℂ ℂ n) (α β : ℂˣ) :
    S.toFun α β = 1 := by
  have hroot : S.root β ≠ 0 := by
    intro hzero
    have hpow := S.root_pow β
    rw [hzero, zero_pow (Nat.ne_of_gt hn)] at hpow
    exact (Units.ne_zero β) hpow.symm
  rw [S.toFun_eq]
  have hfix : S.artin α (S.root β) = S.root β := (S.artin α).commutes _
  rw [hfix, div_self hroot]

private theorem realQuadratic_value (α β : ℝˣ) :
    realQuadratic.toFun α β = if (α : ℝ) < 0 ∧ (β : ℝ) < 0 then -1 else 1 := by
  have hroot : Complex.sqrt ((β : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (Units.ne_zero β)))
  change realArtinMap α (Complex.sqrt ((β : ℝ) : ℂ)) / Complex.sqrt ((β : ℝ) : ℂ) = _
  by_cases ha : (α : ℝ) < 0
  · rw [realArtinMap_of_neg α ha]
    by_cases hb : (β : ℝ) < 0
    · rw [if_pos ⟨ha, hb⟩]
      have hnonneg : (0 : ℂ) ≤ ((-(β : ℝ) : ℝ) : ℂ) :=
        RCLike.ofReal_nonneg.mpr (neg_nonneg.mpr hb.le)
      have hneg := Complex.sqrt_neg_of_nonneg hnonneg
      rw [← Complex.ofReal_neg, neg_neg, Complex.sqrt_of_nonneg hnonneg] at hneg
      rw [hneg] at hroot ⊢
      change (starRingEnd ℂ) (_ * _) / _ = _
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_div, div_self hroot]
    · rw [if_neg (fun h ↦ hb h.2)]
      have hnonneg : (0 : ℂ) ≤ ((β : ℝ) : ℂ) := RCLike.ofReal_nonneg.mpr (le_of_not_gt hb)
      rw [Complex.sqrt_of_nonneg hnonneg] at hroot ⊢
      change (starRingEnd ℂ) (↑_) / _ = _
      rw [Complex.conj_ofReal, div_self hroot]
  · have hap : 0 < (α : ℝ) := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm (Units.ne_zero α))
    rw [if_neg (fun h ↦ ha h.1), realArtinMap_of_pos α hap]
    exact div_self hroot

private theorem complex_one_ne_neg_one : (1 : ℂ) ≠ -1 := by
  intro h
  have hre : (1 : ℝ) = -1 := by simpa using congrArg Complex.re h
  exact (ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans zero_lt_one)) hre

theorem realQuadratic_toFun_eq_neg_one_iff (α β : ℝˣ) :
    realQuadratic.toFun α β = -1 ↔ (α : ℝ) < 0 ∧ (β : ℝ) < 0 := by
  rw [realQuadratic_value]
  by_cases h : (α : ℝ) < 0 ∧ (β : ℝ) < 0 <;> simp [h, complex_one_ne_neg_one]

/-- The quadratic Hilbert symbol on `ℝ` takes the value `1` exactly away from the negative
quadrant: `(α, β)_2 = 1` if and only if `α > 0` or `β > 0`. -/
theorem realQuadratic_toFun_eq_one_iff (α β : ℝˣ) :
    realQuadratic.toFun α β = 1 ↔ 0 < (α : ℝ) ∨ 0 < (β : ℝ) := by
  rw [realQuadratic_value]
  by_cases h : (α : ℝ) < 0 ∧ (β : ℝ) < 0
  · simp [h, not_lt_of_ge h.1.le, not_lt_of_ge h.2.le, Ne.symm complex_one_ne_neg_one]
  · have hpos : 0 < (α : ℝ) ∨ 0 < (β : ℝ) := by
      rcases not_and_or.mp h with ha | hb
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm (Units.ne_zero α)))
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm (Units.ne_zero β)))
    simp [h, hpos]

/-- The quadratic Hilbert symbol on `ℝ` takes values in `μ₂`: `(α, β)_2 ^ 2 = 1` for all
`α β : ℝˣ`. -/
theorem realQuadratic_toFun_sq_eq_one (α β : ℝˣ) : realQuadratic.toFun α β ^ 2 = 1 :=
  realQuadratic.toFun_pow_eq_one α β

end HilbertSymbol
