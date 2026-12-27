/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_161_Basis
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public noncomputable section
namespace NFHalf
open NFQuarter
open NumberField NumberField.Units NumberField.InfinitePlace
open scoped NumberField
set_option backward.isDefEq.respectTransparency false
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

lemma field_discr (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) : discr K = m := by
  obtain ⟨f,_⟩ := equiv_sqrt m x hx
  rw [← NumberField.discr_eq_discr_of_algEquiv _ f,discr_order m h]

set_option maxHeartbeats 1400000 in
lemma unit_sign (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) (hn : m < -3)
    (u : (𝓞 K)ˣ) : u = 1 ∨ u = -1 := by
  obtain ⟨f,_⟩ := equiv_sqrt m x hx
  let y := f.symm (u:K)
  have hy : IsIntegral ℤ y :=
    (u.val.isIntegral_coe).map (f.symm.restrictScalars ℤ)

  obtain ⟨r,s,_,e⟩ := (NumberField.Quadratic.integralClosure_mem_iff_exists_half_add_sqrt m h y).mp hy
  have ey : 2*y = algebraMap ℚ _ (r:ℚ) + algebraMap ℚ _ (s:ℚ) * QuadraticField.sqrt m := by
    rw [e]
    simp only [map_intCast]
    change 2 * (((r:QuadraticField m) + s * QuadraticField.sqrt m) / 2) = (r:QuadraticField m) + s * QuadraticField.sqrt m
    ring
  have hu : |Algebra.norm ℚ (2*y)| = 4 := by
    rw [map_mul,abs_mul]
    have hy' : |Algebra.norm ℚ y| = 1 := by
      unfold y
      rw [Algebra.norm_eq_of_algEquiv]
      exact NumberField.Units.norm K u
    rw [hy',mul_one]
    have he := Algebra.norm_algebraMap (R := ℚ) (S := QuadraticField m) 2
    rw [map_ofNat,QuadraticField.finrank_eq_two] at he
    rw [he];norm_num
  rw [ey,QuadraticField.norm_algebraMap_add_mul_sqrt] at hu
  have hu' : |r^2-s^2*m| = (4:ℤ) := by exact_mod_cast hu
  have he := (abs_le.mp hu'.le).2
  have hs : s = 0 := by
    by_contra hh
    have h1 : 1 ≤ s^2 := by nlinarith [sq_pos_of_ne_zero hh]
    have hn' : m ≤ -5 := by omega
    nlinarith [sq_nonneg r,mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ -m by omega)]
  have hr : r^2 = 2^2 := by simpa [hs,abs_of_nonneg (sq_nonneg r)] using hu'
  have ev : (u:K) = (r:K)/2 := by
    have ht := congrArg f e
    simpa [y,hs,map_ofNat] using ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he|he
  · left
    apply NumberField.Units.coe_injective K
    norm_num [ev,he]
  · right
    apply NumberField.Units.coe_injective K
    norm_num [ev,he]

lemma torsion_two (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) (hn : m < -3) :
    torsionOrder K = 2 := by
  classical
  let := Fintype.ofFinite (torsion K)
  rw [torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun y ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact unit_sign m x hx h hn y.val

end NFHalf
