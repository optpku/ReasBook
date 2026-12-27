/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Definition_10_18
public import NumberFields_Keune_2023.Ch10.Proposition_10_22_Integers
public import NumberFields_Keune_2023.Ch10.Remark_10_16_Ultrametric
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K]

/-- The ultrametric-distance structure on `WithAbs v` induced by the strong triangle inequality
for `v`. -/
theorem isUltrametricDistOfIsNonarchimedean (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) : IsUltrametricDist (WithAbs v) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    change ‖x + y‖ ≤ max ‖x‖ ‖y‖
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add]
    exact h x.ofAbs y.ofAbs

/-- The strong triangle inequality `IsNonarchimedean ⇑v` for the project predicate
`v.IsNonarchimedean`, via `AbsoluteValue.ultrametric_of_intCast_le_one`. -/
theorem isNonarchimedeanOfProject (v : AbsoluteValue K ℝ) (hv : v.IsNonarchimedean) :
    _root_.IsNonarchimedean (fun x : K => v x) :=
  (v.ultrametric_iff_intCast_le_one hv.1).2 hv.2

def closedUnitBallValuationSubring (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) : ValuationSubring K :=
  (let _ultra := v.isUltrametricDistOfIsNonarchimedean h
   (@NormedField.valuation (WithAbs v) _ _).valuationSubring).comap
    (WithAbs.equiv v).symm.toRingHom

def closedUnitBallValuationSubring_of_isNonarchimedean (v : AbsoluteValue K ℝ)
    (hv : v.IsNonarchimedean) : ValuationSubring K :=
  closedUnitBallValuationSubring v (v.isNonarchimedeanOfProject hv)

/-- Membership normal form for the closed unit ball. -/
theorem mem_closedUnitBallValuationSubring_iff (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) (x : K) :
    x ∈ closedUnitBallValuationSubring v h ↔ v x ≤ 1 := by
  letI := v.isUltrametricDistOfIsNonarchimedean h
  change (NormedField.valuation ((WithAbs.equiv v).symm x)) ≤ 1 ↔ _
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,
    WithAbs.norm_eq_apply_ofAbs]
  rfl

theorem closedUnitBallValuationSubring_of_isNonarchimedean_eq (v : AbsoluteValue K ℝ)
    (hv : v.IsNonarchimedean) (h : _root_.IsNonarchimedean (fun x : K => v x)) :
    closedUnitBallValuationSubring_of_isNonarchimedean v hv = closedUnitBallValuationSubring v h :=
  rfl

theorem mem_closedUnitBallValuationSubring_of_isNonarchimedean_iff (v : AbsoluteValue K ℝ)
    (hv : v.IsNonarchimedean) (x : K) :
    x ∈ closedUnitBallValuationSubring_of_isNonarchimedean v hv ↔ v x ≤ 1 :=
  mem_closedUnitBallValuationSubring_iff v (v.isNonarchimedeanOfProject hv) x

/-- The closed unit ball of a nonarchimedean absolute value is the subring
`v.integer h = { x : K | v x ≤ 1 }` of `Ch10/Proposition_10_22_Integers.lean`. -/
theorem closedUnitBallValuationSubring_toSubring (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) :
    (closedUnitBallValuationSubring v h).toSubring = v.integer h := by
  ext x
  exact v.mem_closedUnitBallValuationSubring_iff h x

/-- The closed unit ball of a nonarchimedean absolute value is a local ring. This is mathlib's
`ValuationSubring` locality stamp for the bundled valuation subring. -/
instance instIsLocalRingClosedUnitBallValuationSubring (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) :
    IsLocalRing (closedUnitBallValuationSubring v h) :=
  inferInstance

private theorem mem_closedUnitBall_nonunits_iff (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) (x : K) :
    x ∈ (closedUnitBallValuationSubring v h).nonunits ↔ v x < 1 := by
  rw [ValuationSubring.mem_nonunits_iff_or, mem_closedUnitBallValuationSubring_iff]
  by_cases hx : x = 0
  · simp [hx]
  · rw [or_iff_right hx, map_inv₀, not_le, one_lt_inv₀ (v.pos hx)]

/-- The maximal ideal of the closed unit ball is the open unit ball: for `x` in
`closedUnitBallValuationSubring v h`, `x ∈ 𝔪` exactly when `v x < 1`. -/
theorem mem_maximalIdeal_closedUnitBallValuationSubring_iff (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x))
    (x : closedUnitBallValuationSubring v h) :
    x ∈ IsLocalRing.maximalIdeal (closedUnitBallValuationSubring v h) ↔ v (x : K) < 1 := by
  rw [← ValuationSubring.coe_mem_nonunits_iff]
  exact mem_closedUnitBall_nonunits_iff v h x

/-- The complement of the maximal ideal in the closed unit ball is the unit group, in the form
`R \\ 𝔪 = { x ∈ K | v x = 1 } = Rˣ`. -/
theorem closedUnitBall_nonunits_iff_value_lt_one (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) (x : K) :
    (x ∈ closedUnitBallValuationSubring v h ∧
      x ∉ (closedUnitBallValuationSubring v h).nonunits) ↔ v x = 1 := by
  rw [mem_closedUnitBallValuationSubring_iff, mem_closedUnitBall_nonunits_iff, not_lt]
  exact le_antisymm_iff.symm

/-- Set-level form of the maximal ideal: the maximal ideal of the closed unit ball, viewed as a
subset of `K`, is the open unit ball `{ x : K | v x < 1 }`. -/
theorem maximalIdeal_closedUnitBallValuationSubring (v : AbsoluteValue K ℝ)
    (h : _root_.IsNonarchimedean (fun x : K => v x)) :
    (closedUnitBallValuationSubring v h).nonunits = { x : K | v x < 1 } := by
  ext x
  exact mem_closedUnitBall_nonunits_iff v h x

end AbsoluteValue
