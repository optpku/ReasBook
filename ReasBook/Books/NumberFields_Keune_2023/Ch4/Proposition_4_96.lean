/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import NumberFields_Keune_2023.Ch4.Proposition_4_96_EventualPeriodic
public import Mathlib.NumberTheory.Real.Irrational
public import NumberFields_Keune_2023.Ch4.Remark_4_92
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination

/-! # Proposition 4.55 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Polynomial IntermediateField

private theorem quadratic_of_monic_equation {x : ℝ} (hx : Irrational x)
    (b c : ℚ) (hz : x ^ 2 + (b : ℝ) * x + c = 0) : RealQuadratic.IsQuadratic x := by
  let P : ℚ[X] := X^2+(C b*X+C c)
  have hm : P.Monic := by
    apply monic_X_pow_add
    compute_degree
    norm_num
  have hd : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  have hev : aeval x P = 0 := by simpa [P,add_assoc] using hz
  have hi : IsIntegral ℚ x := ⟨P,hm,hev⟩
  exact le_antisymm ((natDegree_le_of_dvd (minpoly.dvd ℚ x hev) hm.ne_zero).trans hd)
    ((minpoly.two_le_natDegree_iff hi).mpr hx)

private theorem cf_integer_matrix {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ a b c d : ℤ, 0 < c ∧ 0 ≤ d ∧
      x*((c:ℝ)*(Real.gaussMap^[n+1]) x+d) = (a:ℝ)*(Real.gaussMap^[n+1]) x+b := by
  have hshift (y : ℝ) : y = ⌊y⌋+(Real.gaussMap y)⁻¹ := by
    rw [Real.gaussMap_eq_inv_sub_floor,inv_inv]; ring
  induction n with
  | zero =>
    refine ⟨⌊x⌋,1,1,0,by decide, by decide,?_⟩
    have hn := (hx.gaussMap).ne_zero
    simp only [zero_add,Function.iterate_one,Int.cast_one,Int.cast_zero,one_mul,add_zero]
    nth_rw 1 [hshift x]
    field_simp [hn]
  | succ n ih =>
    obtain ⟨a,b,c,d,hc,hd,he⟩ := ih
    let y := (Real.gaussMap^[n+1]) x
    let z := Real.gaussMap y
    let t := ⌊y⌋
    have ht : 0 < t := ContinuedFraction.digits_pos hx n
    have hz : z ≠ 0 := (hx.gaussMap_iterate (n+1)).gaussMap.ne_zero
    refine ⟨a*t+b,a,c*t+d,c, by positivity,hc.le,?_⟩
    change x*((c:ℝ)*y+d)=(a:ℝ)*y+b at he
    rw [Function.iterate_succ_apply']
    change x*((((c*t+d:ℤ):ℝ))*z+c) = (((a*t+b:ℤ):ℝ))*z+a
    have hrel : y = (t:ℝ)+z⁻¹ := hshift y
    rw [hrel] at he
    field_simp [hz] at he
    push_cast
    linear_combination he

theorem isQuadratic_gaussMap_iff (x : ℝ) :
    RealQuadratic.IsQuadratic (Real.gaussMap x) ↔ RealQuadratic.IsQuadratic x := by
  have hshift : (Real.gaussMap x)⁻¹+(⌊x⌋:ℝ) = x := by
    rw [Real.gaussMap_eq_inv_sub_floor,inv_inv]; ring
  have hs : ℚ⟮Real.gaussMap x⟯ = ℚ⟮x⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · change (x-(⌊x⌋:ℝ))⁻¹ ∈ ℚ⟮x⟯
      exact inv_mem (sub_mem (mem_adjoin_simple_self _ _) (intCast_mem _ _))
    · have hh : (Real.gaussMap x)⁻¹+(⌊x⌋:ℝ) ∈ ℚ⟮Real.gaussMap x⟯ :=
        add_mem (inv_mem (mem_adjoin_simple_self _ _)) (intCast_mem _ _)
      rwa [hshift] at hh
  have hi : IsIntegral ℚ (Real.gaussMap x) ↔ IsIntegral ℚ x := by
    have ha : IsIntegral ℚ (⌊x⌋:ℝ) := by
      simpa using (isIntegral_algebraMap (R:=ℚ) (A:=ℝ) (x:=(⌊x⌋:ℚ)))
    constructor
    · intro h
      simpa only [hshift] using h.inv.add ha
    · intro h; exact (h.sub ha).inv
  unfold RealQuadratic.IsQuadratic
  by_cases h : IsIntegral ℚ x
  · rw [← adjoin.finrank (hi.mpr h),← adjoin.finrank h,hs]
  · rw [minpoly.eq_zero h,minpoly.eq_zero (mt hi.mp h)]

theorem isQuadratic_of_hasPurelyPeriodicExpansion {x : ℝ} (hx : Irrational x)
    (h : ContinuedFraction.HasPurelyPeriodicExpansion x) : RealQuadratic.IsQuadratic x := by
  obtain ⟨p,hp,hperiod⟩ := h
  have heq : (Real.gaussMap^[p]) x = x := by
    have hr : ContinuedFraction.digits ((Real.gaussMap^[p]) x) = ContinuedFraction.digits x := by
      funext k
      change ⌊(Real.gaussMap^[k]) ((Real.gaussMap^[p]) x)⌋ = _
      rw [← Function.iterate_add_apply]
      exact hperiod k
    calc (Real.gaussMap^[p]) x = _ := (ContinuedFraction.cfValue_digits (hx.gaussMap_iterate p)).symm
         _ = _ := congrArg ContinuedFraction.cfValue hr
         _ = x := ContinuedFraction.cfValue_digits hx
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨a,b,c,d,hc,_,h⟩ := cf_integer_matrix hx n
  rw [heq] at h
  refine quadratic_of_monic_equation hx (((d-a:ℤ):ℚ)/c) (-(b:ℚ)/c) ?_
  have hc0 : (c:ℝ)≠0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp [hc0]
  linear_combination h

theorem isQuadratic_of_hasEventuallyPeriodicExpansion {x : ℝ} (hx : Irrational x)
    (h : ContinuedFraction.HasEventuallyPeriodicExpansion x) : RealQuadratic.IsQuadratic x := by
  obtain ⟨n,hy⟩ :=
    (ContinuedFraction.hasEventuallyPeriodicExpansion_iff_exists_hasPurelyPeriodicExpansion x).mp h
  have descent (k : ℕ) : RealQuadratic.IsQuadratic ((Real.gaussMap^[k]) x) ↔
      RealQuadratic.IsQuadratic x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',isQuadratic_gaussMap_iff,ih]
  exact (descent n).mp (isQuadratic_of_hasPurelyPeriodicExpansion (hx.gaussMap_iterate n) hy)
