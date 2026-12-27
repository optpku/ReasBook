/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_36_Fiber
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Set Filter Topology

set_option maxHeartbeats 1500000 in
lemma affine_left {f : ℝ → ℝ} {x a b : ℝ} (h : x ∈ Ioc a b) (u c d : ℝ)
    (hf : ∀ y ∈ Icc a b, f y = (u + (y - a) * c) / d) :
    HasDerivWithinAt f (c/d) (Iic x) x := by
  have hd : HasDerivAt (fun y : ℝ => (u+(y-a)*c)/d) (c/d) x := by
    simpa only [one_mul] using ((((hasDerivAt_id' x).sub_const a).mul_const c).const_add u).div_const d
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (self_mem_Iic)
  exact eventually_of_mem (Icc_mem_nhdsLE_of_mem h) hf

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E]

set_option maxHeartbeats 1500000 in
/-- The lower numbering is left-continuous. Using the left derivative at
every real point avoids any exceptional-set convention at the jumps. -/
lemma left_derivative (x : ℝ) :
    HasDerivWithinAt (herbrandPhi F E) (ramificationOrderRatio F E x) (Iic x) x := by
  unfold ramificationOrderRatio ramificationGroupAt
  by_cases h : x ≤ -1
  · rw [if_pos h,Subgroup.card_top]
    let c := (Nat.card Gal(E/F) : ℝ) / Nat.card (ramificationFiltration F E 0)
    have hd : HasDerivAt (fun y : ℝ => c*(y+1)-1) c x := by
      simpa only [mul_one] using (((hasDerivAt_id' x).add_const 1).const_mul c).sub_const 1
    refine hd.hasDerivWithinAt.congr_of_mem (fun y hy => ?_) (self_mem_Iic)
    exact herbrandPhi_of_le_neg_one F E y (le_trans hy h)
      (by rw [decompositionSubgroup_local_integer_eq_top F E,Subgroup.card_top])
  rw [if_neg h]
  by_cases h0 : x ≤ 0
  · have he : ⌈x⌉ = 0 := Int.ceil_eq_iff.mpr ⟨by push_cast; linarith,by simpa using h0⟩
    have hn : (Nat.card (ramificationFiltration F E 0) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.card_pos (α:=ramificationFiltration F E 0)).ne'
    rw [he,div_self hn]
    refine (hasDerivAt_id' x).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (self_mem_Iic)
    exact eventually_of_mem (Icc_mem_nhdsLE_of_mem (show x ∈ Ioc (-1:ℝ) 0 from
      ⟨lt_of_not_ge h,h0⟩)) (herbrandPhi_of_mem_Icc_neg_one_zero F E)
  let j := (⌈x⌉-1).toNat
  have hp : 0 < ⌈x⌉ := by
    have hx := Int.le_ceil x
    by_contra! hn
    exact h0 (hx.trans (by exact_mod_cast hn))
  have hj : ⌈x⌉ = (j:ℤ)+1 := by dsimp [j];omega
  have he := Int.ceil_eq_iff.mp hj
  push_cast at he
  have hx : x ∈ Ioc (j:ℝ) (j+1) := ⟨by linarith [he.1],he.2⟩
  rw [hj]
  exact affine_left hx _ _ _ (herbrandPhi_of_mem_Icc F E j)

end NumberField.Ramification.Restriction
