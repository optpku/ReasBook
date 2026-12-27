/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.NumberTheory.LocalField.Basic

open scoped ValuativeRel WithZero
open ValuativeRel (valuation)

@[expose] public section

noncomputable section

namespace NumberField

/-- The residue-field power `N(𝔭_K)^{v}` of a valued field `K`: the `v`-th power of the
cardinality of the residue field `𝓀[K]`. -/
def residueValuationPower (K : Type u) [Field K] [ValuativeRel K] (v : ℕ) : ℕ :=
  Nat.card 𝓀[K] ^ v

/-- Companion evaluation lemma for `residueValuationPower`. -/
theorem residueValuationPower_apply (K : Type u) [Field K] [ValuativeRel K] (v : ℕ) :
    residueValuationPower K v = Nat.card 𝓀[K] ^ v := rfl

def valueGroupIntCoord (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (y : ℤᵐ⁰) : ℤ :=
  if h : y = 0 then 0
  else
    WithZero.logEquiv
      ((WithZero.unitsWithZeroEquiv.symm : Multiplicative ℤ → (ℤᵐ⁰)ˣ) (WithZero.unzero h))

/-- The integer coordinate of the valuation of `x` in a nonarchimedean local field, in the
canonical normalization of the value group. In this normalization the coordinate is the negative
of the usual valuation `v_K(x)`; the valuation of `0` is sent to `0`. -/
def normalizedValuation (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℤ :=
  valueGroupIntCoord K (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x))

/-- Companion evaluation lemma for `normalizedValuation`. -/
theorem normalizedValuation_apply (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) :
    normalizedValuation K x =
      valueGroupIntCoord K
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x)) := rfl

def valuationOfNat (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) : ℕ :=
  (valueGroupIntCoord K
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (n : K)))).natAbs

/-- Companion evaluation lemma for `valuationOfNat`. -/
theorem valuationOfNat_apply (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :
    valuationOfNat K n =
      (valueGroupIntCoord K
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K (n : K)))).natAbs := rfl

open IsNonarchimedeanLocalField
set_option backward.isDefEq.respectTransparency false
variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

lemma valueGroupIntCoord_log (y : ℤᵐ⁰) : valueGroupIntCoord K y = WithZero.log y := by
  by_cases h : y = 0
  · subst y; simp [valueGroupIntCoord]
  · rw [valueGroupIntCoord,dif_neg h]
    cases y with
    | zero => exact (h rfl).elim
    | coe x => rfl

set_option maxHeartbeats 1200000 in
/-- The coordinate of an integral element is nonpositive. -/
lemma normalizedValuation_nonpos (n : ℕ) : normalizedValuation K (n : K) ≤ 0 := by
  let e := valueGroupWithZeroIsoInt K
  have hi : valuation K (n : K) ≤ 1 := by
    have h := ((n : 𝒪[K])).property
    change valuation K ((algebraMap 𝒪[K] K) (n : 𝒪[K])) ≤ 1 at h
    simpa only [map_natCast] using h
  rw [normalizedValuation,valueGroupIntCoord_log]
  by_cases h : e (valuation K (n : K)) = 0
  · change WithZero.log (e _) ≤ _
    simp [h]
  exact (WithZero.log_le_iff_le_exp h).mpr (by simpa using e.strictMono.monotone hi)

/-- The coordinate is −v_K(n), not the negative of the integer n. -/
theorem normalizedValuation_coordinate_eq_neg (n : ℕ)
    (_h_coeff : valuation K (n : K) ≠ 0) :
    normalizedValuation K (n : K) = -(valuationOfNat K n : ℤ) := by
  change normalizedValuation K (n : K) = -((normalizedValuation K (n : K)).natAbs : ℤ)
  rw [Int.natCast_natAbs,abs_of_nonpos (normalizedValuation_nonpos K n),neg_neg]

theorem valuationOfNat_eq_neg_normalizedValuation (n : ℕ)
    (h_coeff : valuation K (n : K) ≠ 0) :
    (valuationOfNat K n : ℤ) = -normalizedValuation K (n : K) := by
  rw [normalizedValuation_coordinate_eq_neg K n h_coeff,neg_neg]

set_option maxHeartbeats 1200000 in
lemma uniformizer_coord :
    ∃ π : 𝒪[K], valueGroupWithZeroIsoInt K (valuation K (π : K)) = WithZero.exp (-1 : ℤ) ∧
      𝓂[K] = Ideal.span {π} := by
  let e := valueGroupWithZeroIsoInt K
  obtain ⟨x,hx⟩ := (e.surjective.comp ValuativeRel.valuation_surjective) (WithZero.exp (-1 : ℤ))
  change e (valuation K x) = _ at hx
  have ht : valuation K x < 1 := e.strictMono.lt_iff_lt.mp (by
    rw [hx,map_one,← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by decide))
  let π : 𝒪[K] := ⟨x,ht.le⟩
  refine ⟨π,hx,Ideal.ext fun y => ?_⟩
  rw [Ideal.mem_span_singleton,(Valuation.integer.integers (valuation K)).dvd_iff_le,
    IsLocalRing.mem_maximalIdeal]
  change ¬IsUnit y ↔ _
  rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change valuation K (y : K) < 1 ↔ valuation K (y : K) ≤ valuation K x
  refine ⟨fun hy => ?_,fun h => lt_of_le_of_lt h ht⟩
  rw [← e.strictMono.le_iff_le,hx]
  by_cases hz : e (valuation K (y : K)) = 0
  · rw [hz]; exact zero_le
  have hg := e.strictMono hy
  rw [map_one,← WithZero.exp_zero,← WithZero.log_lt_iff_lt_exp hz] at hg
  rw [← WithZero.log_le_iff_le_exp hz]
  omega

set_option maxHeartbeats 1200000 in
/-- The valuation is characterized by the ideal generated by the nonzero integer. -/
theorem valuationOfNat_of_natCast_ne_zero (n : ℕ) (h_coeff : valuation K (n : K) ≠ 0) :
    Ideal.span {(n : 𝒪[K])} = 𝓂[K] ^ valuationOfNat K n := by
  obtain ⟨π,hπ,hp⟩ := uniformizer_coord K
  rw [hp,Ideal.span_singleton_pow]
  let e := valueGroupWithZeroIsoInt K
  have hv : valuation K (n : K) = valuation K (π : K) ^ valuationOfNat K n := by
    apply e.injective
    change e (valuation K (n : K)) = e (valuation K (π : K) ^ valuationOfNat K n)
    rw [map_pow,show e (valuation K (π : K)) = _ from hπ,← WithZero.exp_nsmul, Int.nsmul_eq_mul,
      mul_neg_one,valuationOfNat_eq_neg_normalizedValuation K n h_coeff,neg_neg,normalizedValuation,
      valueGroupIntCoord_log,WithZero.exp_log ((map_ne_zero e).mpr h_coeff)]
  ext y
  simp only [Ideal.mem_span_singleton,(Valuation.integer.integers (valuation K)).dvd_iff_le,
    map_natCast,map_pow]
  exact iff_of_eq (congrArg (fun t => valuation K (y : K) ≤ t) hv)

end NumberField
end
end
