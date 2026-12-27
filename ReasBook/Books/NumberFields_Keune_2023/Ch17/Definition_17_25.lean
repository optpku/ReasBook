/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Order.Monotone.Union
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

noncomputable section

open scoped BigOperators

universe u

namespace Ideal

open Set
variable {S : Type*} [CommRing S] (I : Ideal S)
variable (G : Type*) [Group G] [MulAction G S] [Finite G]

theorem hasseHerbrandPhi_continuous : Continuous (hasseHerbrandPhi I G) := by
  have hneg : ContinuousOn (hasseHerbrandPhi I G) (Iic (-1 : ℝ)) := by
    refine (show Continuous (fun x : ℝ =>
      (Nat.card G : ℝ) / (Nat.card (I.inertia G) : ℝ) * (x + 1) - 1) by
        fun_prop).continuousOn.congr ?_
    exact fun x hx ↦ hasseHerbrandPhi_of_le_neg_one I G x hx
  have hcentral : ContinuousOn (hasseHerbrandPhi I G) (Icc (-1 : ℝ) 0) :=
    continuous_id.continuousOn.congr fun x hx ↦ hasseHerbrandPhi_of_mem_Icc_neg_one_zero I G x hx
  have hnonpos : ContinuousOn (hasseHerbrandPhi I G) (Iic (0 : ℝ)) := by
    rw [← Iic_union_Icc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 0)]
    exact hneg.union_of_isClosed hcentral isClosed_Iic isClosed_Icc
  have hpos (n : ℕ) : ContinuousOn (hasseHerbrandPhi I G) (Icc (n : ℝ) (n + 1)) := by
    refine (show Continuous (fun x : ℝ =>
      ((∑ k ∈ Finset.Icc 1 n, (Nat.card ((I ^ (k + 1)).inertia G) : ℝ)) +
        (x - (n : ℝ)) * (Nat.card ((I ^ (n + 2)).inertia G) : ℝ)) /
      (Nat.card (I.inertia G) : ℝ)) by fun_prop).continuousOn.congr ?_
    exact fun x hx ↦ hasseHerbrandPhi_of_mem_Icc I G n x hx
  have hle (n : ℕ) : ContinuousOn (hasseHerbrandPhi I G) (Iic (n : ℝ)) := by
    induction n with
    | zero => simpa using hnonpos
    | succ n ih =>
      rw [Nat.cast_succ, ← Iic_union_Icc_eq_Iic (by linarith : (n : ℝ) ≤ n + 1)]
      exact ih.union_of_isClosed (hpos n) isClosed_Iic isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact (hle n x hn.le).continuousAt (Iic_mem_nhds hn)

theorem hasseHerbrandPhi_strictMono : StrictMono (hasseHerbrandPhi I G) := by
  have hcard (P : Ideal S) : (0 : ℝ) < Nat.card (P.inertia G) := by
    exact_mod_cast (Finite.card_pos (α := P.inertia G))
  have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast (Finite.card_pos (α := G))
  have hneg : StrictMonoOn (hasseHerbrandPhi I G) (Iic (-1 : ℝ)) := by
    intro x hx y hy hxy
    rw [hasseHerbrandPhi_of_le_neg_one I G x hx, hasseHerbrandPhi_of_le_neg_one I G y hy]
    exact sub_lt_sub_right
      (mul_lt_mul_of_pos_left (add_lt_add_left hxy 1) (div_pos hG (hcard I))) 1
  have hcentral : StrictMonoOn (hasseHerbrandPhi I G) (Icc (-1 : ℝ) 0) := by
    intro x hx y hy hxy
    rwa [hasseHerbrandPhi_of_mem_Icc_neg_one_zero I G x hx,
      hasseHerbrandPhi_of_mem_Icc_neg_one_zero I G y hy]
  have hnonpos : StrictMonoOn (hasseHerbrandPhi I G) (Iic (0 : ℝ)) := by
    have h₁ : (-1 : ℝ) ≤ 0 := by norm_num
    rw [← Iic_union_Icc_eq_Iic h₁]
    exact hneg.union hcentral isGreatest_Iic (isLeast_Icc h₁)
  have hpos (n : ℕ) : StrictMonoOn (hasseHerbrandPhi I G) (Icc (n : ℝ) (n + 1)) := by
    intro x hx y hy hxy
    rw [hasseHerbrandPhi_of_mem_Icc I G n x hx, hasseHerbrandPhi_of_mem_Icc I G n y hy]
    exact div_lt_div_of_pos_right
      (add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hxy _) (hcard _)) _)
      (hcard I)
  have hle (n : ℕ) : StrictMonoOn (hasseHerbrandPhi I G) (Iic (n : ℝ)) := by
    induction n with
    | zero => simpa using hnonpos
    | succ n ih =>
      have hn : (n : ℝ) ≤ n + 1 := by linarith
      rw [Nat.cast_succ, ← Iic_union_Icc_eq_Iic hn]
      exact ih.union (hpos n) isGreatest_Iic (isLeast_Icc hn)
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_nat_gt y
  exact hle n (hxy.le.trans hn.le) hn.le hxy

end Ideal

namespace NumberField

namespace Ramification

section Herbrand

variable (F : Type u) [Field F] (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]
  [FiniteDimensional F E]

omit [FiniteDimensional F E] in
private theorem card_ramificationFiltration (i : ℤ) :
    Nat.card (ramificationFiltration F E i) =
      Nat.card (((IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring) ^
        (i + 1).toNat).inertia
        ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F)) :=
  Subgroup.card_subtype _ _

omit [FiniteDimensional F E] in
private theorem card_ramificationFiltration_zero :
    Nat.card (ramificationFiltration F E 0) =
      Nat.card ((IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring).inertia
        ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F)) := by
  simp [card_ramificationFiltration]

theorem herbrandPhi_of_le_neg_one (x : ℝ) (hx : x ≤ -1)
    (hcard : Nat.card Gal(E/F) =
      Nat.card ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F)) :
    herbrandPhi F E x =
      (Nat.card Gal(E/F) : ℝ) / (Nat.card (ramificationFiltration F E 0) : ℝ) * (x + 1) - 1 := by
  rw [herbrandPhi_def, Ideal.hasseHerbrandPhi_of_le_neg_one _ _ x hx,
    card_ramificationFiltration_zero F E, hcard]

theorem herbrandPhi_of_mem_Icc_neg_one_zero (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    herbrandPhi F E x = x := by
  exact Ideal.hasseHerbrandPhi_of_mem_Icc_neg_one_zero _ _ x hx

theorem herbrandPhi_of_mem_Icc (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :
    herbrandPhi F E x =
      ((∑ k ∈ Finset.Icc 1 m, (Nat.card (ramificationFiltration F E (k : ℤ)) : ℝ)) +
          (x - (m : ℝ)) * (Nat.card (ramificationFiltration F E ((m : ℤ) + 1)) : ℝ)) /
        (Nat.card (ramificationFiltration F E 0) : ℝ) := by
  rw [herbrandPhi_def, Ideal.hasseHerbrandPhi_of_mem_Icc _ _ m x hx,
    card_ramificationFiltration_zero F E]
  have hcast (k : ℕ) : ((k : ℤ) + 1).toNat = k + 1 := by omega
  have hcast' : ((m : ℤ) + 1 + 1).toNat = m + 2 := by omega
  simp only [card_ramificationFiltration, hcast, hcast']

theorem herbrandPhi_natCast (m : ℕ) :
    herbrandPhi F E (m : ℝ) =
      (∑ k ∈ Finset.Icc 1 m, (Nat.card (ramificationFiltration F E (k : ℤ)) : ℝ)) /
        (Nat.card (ramificationFiltration F E 0) : ℝ) := by
  rw [herbrandPhi_of_mem_Icc F E m m ⟨le_rfl, by linarith⟩]
  simp

theorem herbrandPhi_continuous : Continuous (herbrandPhi F E) :=
  Ideal.hasseHerbrandPhi_continuous _ _

theorem herbrandPhi_strictMono : StrictMono (herbrandPhi F E) :=
  Ideal.hasseHerbrandPhi_strictMono _ _

theorem herbrandPhi_surjective : Function.Surjective (herbrandPhi F E) := by
  let A : ℝ := Nat.card (ramificationFiltration F E 0)
  let D := (ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F
  let b : ℝ := (Nat.card D : ℝ) / A
  have hA : 0 < A := by
    change (0 : ℝ) < (Nat.card (ramificationFiltration F E 0) : ℝ)
    exact_mod_cast (Finite.card_pos : 0 < Nat.card (ramificationFiltration F E 0))
  have hb : 0 < b := by
    exact div_pos (by exact_mod_cast (Finite.card_pos : 0 < Nat.card D)) hA
  intro y
  obtain ⟨n, hn⟩ := exists_nat_ge (y * A)
  have hsum : (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n,
      (Nat.card (ramificationFiltration F E (k : ℤ)) : ℝ) := by
    calc
      (n : ℝ) = ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
        exact_mod_cast (Finite.card_pos : 0 < Nat.card (ramificationFiltration F E (k : ℤ)))
  let a : ℝ := min (-1) ((y + 1) / b - 1)
  have ha : a ≤ -1 := min_le_left _ _
  have hay : a ≤ (y + 1) / b - 1 := min_le_right _ _
  have hleft : herbrandPhi F E a ≤ y := by
    rw [herbrandPhi_def, Ideal.hasseHerbrandPhi_of_le_neg_one _ _ a ha]
    rw [← card_ramificationFiltration_zero]
    change b * (a + 1) - 1 ≤ y
    have hh : b * (a + 1) ≤ y + 1 := by
      rw [mul_comm, ← le_div_iff₀ hb]
      linarith
    linarith
  have hright : y ≤ herbrandPhi F E (n : ℝ) := by
    rw [herbrandPhi_natCast, le_div_iff₀ hA]
    exact hn.trans hsum
  have han : a ≤ (n : ℝ) := ha.trans ((by norm_num : (-1 : ℝ) ≤ 0).trans (Nat.cast_nonneg n))
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc han
    (herbrandPhi_continuous F E).continuousOn ⟨hleft, hright⟩
  exact ⟨x, hx⟩

noncomputable def herbrandPhiHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (herbrandPhi F E) (herbrandPhi_strictMono F E)
    (herbrandPhi_surjective F E)).toHomeomorph

theorem herbrandPhiHomeomorph_apply (x : ℝ) :
    herbrandPhiHomeomorph F E x = herbrandPhi F E x := rfl

theorem herbrandPhiHomeomorph_symm_apply (y : ℝ) :
    herbrandPhi F E ((herbrandPhiHomeomorph F E).symm y) = y :=
  (herbrandPhiHomeomorph F E).apply_symm_apply y

end Herbrand

end Ramification

end NumberField
