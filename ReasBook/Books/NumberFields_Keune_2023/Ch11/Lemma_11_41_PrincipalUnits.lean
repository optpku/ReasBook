/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

noncomputable section

universe u

namespace ValuationSubring

variable {K : Type u} [Field K]

variable (A : ValuationSubring K)

def higherPrincipalUnitGroup (m : ℕ) : Subgroup Kˣ where
  carrier :=
    {x : Kˣ | x ∈ A.unitGroup ∧
      ∃ a ∈ IsLocalRing.maximalIdeal A ^ m, (x : K) = 1 + (a : K)}
  mul_mem' := by
    rintro x y ⟨hx, a, ha, hxa⟩ ⟨hy, b, hb, hyb⟩
    refine ⟨A.unitGroup.mul_mem hx hy, a + b + a * b, ?_, ?_⟩
    · exact (IsLocalRing.maximalIdeal A ^ m).add_mem
        ((IsLocalRing.maximalIdeal A ^ m).add_mem ha hb)
        ((IsLocalRing.maximalIdeal A ^ m).mul_mem_left a hb)
    · change (x : K) * (y : K) = 1 + ((a : K) + (b : K) + (a : K) * (b : K))
      rw [hxa, hyb]
      ring
  one_mem' := by
    refine ⟨A.unitGroup.one_mem, (0 : A), (IsLocalRing.maximalIdeal A ^ m).zero_mem, ?_⟩
    change (1 : K) = 1 + 0
    simp
  inv_mem' := by
    rintro x ⟨hx, a, ha, hxa⟩
    have hxi : x⁻¹ ∈ A.unitGroup := A.unitGroup.inv_mem hx
    have hxiA : ((x⁻¹ : Kˣ) : K) ∈ A := by
      have hv := (A.mem_unitGroup_iff (x⁻¹ : Kˣ)).mp hxi
      have hle := le_of_eq hv
      exact mem_of_valuation_le_one A _ hle
    let b : A := ⟨((x⁻¹ : Kˣ) : K), hxiA⟩
    refine ⟨hxi, (-a) * b, ?_, ?_⟩
    · rw [mul_comm]
      exact (IsLocalRing.maximalIdeal A ^ m).mul_mem_left b
        ((IsLocalRing.maximalIdeal A ^ m).neg_mem ha)
    · change ((x⁻¹ : Kˣ) : K) = 1 + (-(a : K)) * ((x⁻¹ : Kˣ) : K)
      have hn : (x : K) ≠ 0 := Units.ne_zero x
      have hprod : (x : K) * ((x⁻¹ : Kˣ) : K) = 1 := by
        rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ hn]
      calc
        ((x⁻¹ : Kˣ) : K) = (x : K) * ((x⁻¹ : Kˣ) : K) + (-(a : K)) * ((x⁻¹ : Kˣ) : K) := by
          rw [hxa]
          ring
        _ = 1 + (-(a : K)) * ((x⁻¹ : Kˣ) : K) := by rw [hprod]

/-- Membership in the higher principal unit group: an element `x` of `Kˣ` lies in
`A.higherPrincipalUnitGroup m` exactly when it is a unit of `A` and is of the form `1 + a` with
`a ∈ 𝔪_A ^ m`. -/
theorem mem_higherPrincipalUnitGroup_iff {m : ℕ} {x : Kˣ} :
    x ∈ A.higherPrincipalUnitGroup m ↔
      x ∈ A.unitGroup ∧ ∃ a ∈ IsLocalRing.maximalIdeal A ^ m, (x : K) = 1 + (a : K) :=
  Iff.rfl

/-- The zeroth higher principal unit group is the unit group of `A` (`𝔪_A ^ 0 = ⊤`). -/
theorem higherPrincipalUnitGroup_zero : A.higherPrincipalUnitGroup 0 = A.unitGroup := by
  ext x
  constructor
  · exact fun h => h.1
  · intro h
    have hx : (x : K) ∈ A := by
      exact A.mem_of_valuation_le_one _ ((A.mem_unitGroup_iff x).mp h).le
    let a : A := ⟨(x : K) - 1, A.sub_mem hx A.one_mem⟩
    exact ⟨h, a, by simp, by change (x : K) = 1 + ((x : K) - 1); ring⟩

/-- The first higher principal unit group is mathlib's principal unit group `A.principalUnitGroup`,
i.e. the group `1 + 𝔪_A` of principal units of `A`. -/
theorem higherPrincipalUnitGroup_one : A.higherPrincipalUnitGroup 1 = A.principalUnitGroup := by
  ext x
  constructor
  · rintro ⟨hx, a, ha, hxa⟩
    rw [pow_one] at ha
    change A.valuation ((x : K) - 1) < 1
    rw [hxa, add_sub_cancel_left]
    exact (A.valuation_lt_one_iff a).mp ha
  · intro hx
    have hu := A.principal_units_le_units hx
    have hval : A.valuation (x : K) = 1 := (A.mem_unitGroup_iff x).mp hu
    let a : A := ⟨(x : K) - 1, A.sub_mem (A.mem_of_valuation_le_one _ hval.le) A.one_mem⟩
    exact ⟨hu, a, by rw [pow_one]; exact (A.valuation_lt_one_iff a).mpr hx,
      by change (x : K) = 1 + ((x : K) - 1); ring⟩

/-- The higher principal unit groups are antitone in the level: `1 + 𝔪_A ^ n ≤ 1 + 𝔪_A ^ m`
whenever `m ≤ n`. -/
theorem higherPrincipalUnitGroup_antitone : Antitone (A.higherPrincipalUnitGroup ·) := by
  intro m n h x hx
  obtain ⟨hu,a,ha,he⟩ := hx
  exact ⟨hu,a,Ideal.pow_le_pow_right h ha,he⟩

theorem higherPrincipalUnitGroup_le_principalUnitGroup {m : ℕ} (hm : 1 ≤ m) :
    A.higherPrincipalUnitGroup m ≤ A.principalUnitGroup := by
  rw [← higherPrincipalUnitGroup_one A]
  exact higherPrincipalUnitGroup_antitone A hm

end ValuationSubring
