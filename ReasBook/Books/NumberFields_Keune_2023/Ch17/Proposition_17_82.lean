/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import NumberFields_Keune_2023.Ch17.Definition_17_31
public import NumberFields_Keune_2023.Ch17.Theorem_17_111_UpperRamification
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace NumberFieldText.Ch17

universe u

open scoped BigOperators
open NumberField.Ramification

section HerbrandIntervals

open Set
open scoped Topology

variable (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [ValuativeRel E]

local notation "φ" => herbrandPhi F E
local notation "ψₕ" => psi (herbrandPhiHomeomorph F E)
local notation "V" => ramificationFiltration F E
local notation "c" => (fun j : ℤ ↦ (Nat.card (V j) : ℝ))

private theorem order_pos (j : ℤ) : 0 < c j := by
  change (0 : ℝ) < (Nat.card (V j) : ℝ)
  exact_mod_cast (Nat.card_pos : 0 < Nat.card (V j))

private theorem herbrand_inverse_affine (m : ℕ) (y : ℝ)
    (hy : y ∈ Set.Icc (φ m) (φ ((m : ℝ) + 1))) :
    ψₕ y = (m : ℝ) + (y - φ m) * (c 0 / c ((m : ℤ) + 1)) := by
  let z := ψₕ y
  have hzy : φ z = y := herbrandPhiHomeomorph_symm_apply F E y
  have hz : z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
    have hmono := herbrandPhi_strictMono F E
    exact ⟨hmono.le_iff_le.mp (by simpa [hzy] using hy.1),
      hmono.le_iff_le.mp (by simpa [hzy] using hy.2)⟩
  have hφ := herbrandPhi_of_mem_Icc F E m z hz
  rw [hzy] at hφ
  change z = _
  rw [herbrandPhi_natCast]
  have h0 := (order_pos F E 0).ne'
  have hm := (order_pos F E ((m : ℤ) + 1)).ne'
  field_simp [h0, hm] at hφ ⊢
  linarith only [hφ]

private theorem herbrand_inverse_deriv_piece (m : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (m : ℝ) + (z - φ m) * (c 0 / c ((m : ℤ) + 1)))
      (c 0 / c ((m : ℤ) + 1)) y := by
  simpa only [id, one_mul] using (((hasDerivAt_id y).sub_const (φ m)).mul_const
    (c 0 / c ((m : ℤ) + 1))).const_add (m : ℝ)

private theorem equal_orders_of_no_inverse_break (m : ℕ)
    (h : ¬ inverseHerbrandHasBreak ψₕ (φ m)) :
    c ((m : ℤ) + 1) = c (m : ℤ) := by
  have hmono := herbrandPhi_strictMono F E
  have hr : HasDerivWithinAt ψₕ (c 0 / c ((m : ℤ) + 1)) (Set.Ici (φ m)) (φ m) := by
    apply (herbrand_inverse_deriv_piece F E m (φ m)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    · filter_upwards [Icc_mem_nhdsGE (hmono (show (m : ℝ) < (m : ℝ) + 1 by linarith))] with y hy
      exact herbrand_inverse_affine F E m y hy
    · exact Set.self_mem_Ici
  have hl : HasDerivWithinAt ψₕ (c 0 / c (m : ℤ)) (Set.Iic (φ m)) (φ m) := by
    cases m with
    | zero =>
      have h0 : φ 0 = 0 := by rw [herbrandPhi_of_mem_Icc_neg_one_zero F E 0 (by norm_num)]
      simp only [Nat.cast_zero, div_self (order_pos F E 0).ne', h0]
      apply (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      · filter_upwards [Icc_mem_nhdsLE (show (-1 : ℝ) < 0 by norm_num)] with y hy
        have he := herbrandPhi_of_mem_Icc_neg_one_zero F E y hy
        exact hmono.injective ((herbrandPhiHomeomorph_symm_apply F E y).trans he.symm)
      · exact Set.self_mem_Iic
    | succ m =>
      have hm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      rw [hm, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by norm_cast]
      apply (herbrand_inverse_deriv_piece F E m (φ ((m : ℝ) + 1))).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      · filter_upwards [Icc_mem_nhdsLE (hmono (show (m : ℝ) < (m : ℝ) + 1 by linarith))] with y hy
        exact herbrand_inverse_affine F E m y hy
      · exact Set.self_mem_Iic
  have hh : derivWithin ψₕ (Ici (φ m)) (φ m) / derivWithin ψₕ (Iic (φ m)) (φ m) = 1 :=
    not_ne_iff.mp h
  rw [hr.derivWithin (uniqueDiffWithinAt_Ici _), hl.derivWithin (uniqueDiffWithinAt_Iic _)] at hh
  have h0 := (order_pos F E 0).ne'
  have ha := (order_pos F E (m : ℤ)).ne'
  have hb := (order_pos F E ((m : ℤ) + 1)).ne'
  field_simp [h0, ha, hb] at hh
  exact hh.symm

private theorem sum_Ioc_append (f : ℤ → ℝ) {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    (∑ j ∈ Finset.Ioc a b, f j) + (∑ j ∈ Finset.Ioc b d, f j) =
      ∑ j ∈ Finset.Ioc a d, f j := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbd, Finset.sum_union]
  apply Finset.disjoint_left.2
  intro j hj hk
  exact (Finset.mem_Ioc.mp hj).2.not_gt (Finset.mem_Ioc.mp hk).1

private theorem phi_at_neg_one : φ (-1) = -1 :=
  herbrandPhi_of_mem_Icc_neg_one_zero F E (-1) (by norm_num)

private theorem phi_step (j : ℤ) (hj : -1 ≤ j) :
    φ ((j : ℝ) + 1) - φ (j : ℝ) = c (j + 1) / c 0 := by
  by_cases hjneg : j = -1
  · subst j
    have hz : φ 0 = 0 := herbrandPhi_of_mem_Icc_neg_one_zero F E 0 (by norm_num)
    simp [hz, phi_at_neg_one F E]
  · let m := j.toNat
    have hm : (m : ℤ) = j := Int.toNat_of_nonneg (by omega)
    rw [← hm, Int.cast_natCast]
    rw [herbrandPhi_of_mem_Icc F E m ((m : ℝ) + 1) ⟨by linarith, le_rfl⟩,
      herbrandPhi_natCast]
    rw [← sub_div]
    congr 1
    ring

private theorem phi_difference (a b : ℤ) (ha : -1 ≤ a) (hab : a ≤ b) :
    φ (b : ℝ) - φ (a : ℝ) = ∑ j ∈ Finset.Ioc a b, c j / c 0 := by
  let motive (k : ℤ) (_ : a ≤ k) :=
    φ (k : ℝ) - φ (a : ℝ) = ∑ j ∈ Finset.Ioc a k, c j / c 0
  refine Int.leInduction (motive := motive) ?_ ?_ b hab
  · simp [motive]
  · intro k hak ih
    change φ ((k + 1 : ℤ) : ℝ) - φ (a : ℝ) = ∑ j ∈ Finset.Ioc a (k + 1), c j / c 0
    change φ (k : ℝ) - φ (a : ℝ) = ∑ j ∈ Finset.Ioc a k, c j / c 0 at ih
    rw [Int.cast_add, Int.cast_one,
      ← sum_Ioc_append (fun j ↦ c j / c 0) hak (by omega : k ≤ k + 1)]
    have hs : Finset.Ioc k (k + 1) = {k + 1} := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hs, Finset.sum_singleton, ← ih, ← phi_step F E k (by omega)]
    ring

private theorem strictMonoOn_integer_inverse (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → φ (p n : ℝ) = (n : ℝ)) :
    StrictMonoOn p (Set.Ici (-1)) := by
  intro a ha b hb hab
  have hh : φ (p a : ℝ) < φ (p b : ℝ) := by
    rw [hp a ha, hp b hb]
    exact_mod_cast hab
  exact_mod_cast (herbrandPhi_strictMono F E).lt_iff_lt.mp hh

private theorem integer_inverse_neg_one (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → φ (p n : ℝ) = (n : ℝ)) :
    p (-1) = -1 := by
  have hneg : φ ((-1 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    exact phi_at_neg_one F E
  exact_mod_cast (herbrandPhi_strictMono F E).injective ((hp (-1) le_rfl).trans hneg.symm)

private theorem lower_ramification_sum_over_upper_interval_proof
    (p : ℤ → ℤ) (hp : ∀ n : ℤ, -1 ≤ n → φ (p n : ℝ) = (n : ℝ))
    (hbreak : ∀ x : ℝ, inverseHerbrandHasBreak ψₕ x → ∃ m : ℤ, x = (m : ℝ))
    (i : ℕ) :
    (∑ j ∈ Finset.Ioc (p ((i : ℤ) - 1)) (p (i : ℤ)), (c j - 1)) =
      c 0 * (1 - 1 / c (p (i : ℤ))) := by
  let a := p ((i : ℤ) - 1)
  let b := p (i : ℤ)
  have hpmono := (strictMonoOn_integer_inverse F E p hp).monotoneOn
  have hd₁ : ((i : ℤ) - 1) ∈ Set.Ici (-1) := Set.mem_Ici.mpr (by omega)
  have hd₂ : (i : ℤ) ∈ Set.Ici (-1) := Set.mem_Ici.mpr (by omega)
  have ha : -1 ≤ a := by
    have h : p (-1) ≤ a := hpmono Set.self_mem_Ici hd₁ (by omega)
    rwa [integer_inverse_neg_one F E p hp] at h
  have hab : a ≤ b := hpmono hd₁ hd₂ (by omega)
  have hφa : φ (a : ℝ) = (i : ℝ) - 1 := by
    simpa [a] using hp ((i : ℤ) - 1) (by omega)
  have hφb : φ (b : ℝ) = (i : ℝ) := by simpa [b] using hp (i : ℤ) (by omega)
  have hlt (j : ℤ) (hja : a < j) (hjb : j < b) : c j = c (j + 1) := by
    have hnj : 0 ≤ j := by omega
    let m := j.toNat
    have hm : (m : ℤ) = j := Int.toNat_of_nonneg hnj
    have hcast : (m : ℝ) = (j : ℝ) := by exact_mod_cast hm
    have hmono := herbrandPhi_strictMono F E
    have h₁ : (i : ℝ) - 1 < φ (j : ℝ) := hφa ▸ (hmono (by exact_mod_cast hja) : φ (a : ℝ) < φ (j : ℝ))
    have h₂ : φ (j : ℝ) < (i : ℝ) := hφb ▸ (hmono (by exact_mod_cast hjb) : φ (j : ℝ) < φ (b : ℝ))
    have hnobreak : ¬ inverseHerbrandHasBreak ψₕ (φ m) := by
      intro h
      obtain ⟨k,hk⟩ := hbreak _ h
      rw [hcast] at hk
      have hi₁ : (i : ℤ) - 1 < k := by exact_mod_cast (show (i : ℝ) - 1 < (k : ℝ) by linarith)
      have hi₂ : k < (i : ℤ) := by exact_mod_cast (show (k : ℝ) < (i : ℝ) by linarith)
      omega
    simpa only [hm] using (equal_orders_of_no_inverse_break F E m hnobreak).symm
  have hconst (j : ℤ) (hj : j ∈ Finset.Ioc a b) : c j = c b := by
    have hj' := Finset.mem_Ioc.mp hj
    let motive (k : ℤ) (_ : j ≤ k) := k ≤ b → c j = c k
    refine Int.leInduction (motive := motive) (fun _ ↦ rfl) ?_ b hj'.2 le_rfl
    intro k hjk ih hkb
    exact (ih (by omega)).trans (hlt k (by omega) (by omega))
  have hlength := phi_difference F E a b ha hab
  rw [hφa, hφb] at hlength
  have hlhs : (∑ j ∈ Finset.Ioc a b, (c j - 1)) =
      ((Finset.Ioc a b).card : ℝ) * (c b - 1) := by
    simp [Finset.sum_congr rfl (fun j hj ↦ by rw [hconst j hj] :
      ∀ j ∈ Finset.Ioc a b, c j - 1 = c b - 1)]
    ring
  have hsum : (∑ j ∈ Finset.Ioc a b, c j / c 0) =
      ((Finset.Ioc a b).card : ℝ) * (c b / c 0) := by
    simp [Finset.sum_congr rfl (fun j hj ↦ by rw [hconst j hj] :
      ∀ j ∈ Finset.Ioc a b, c j / c 0 = c b / c 0)]
  rw [hsum] at hlength
  change (∑ j ∈ Finset.Ioc a b, (c j - 1)) = c 0 * (1 - 1 / c b)
  rw [hlhs]
  field_simp [(order_pos F E 0).ne'] at hlength
  have he : ((Finset.Ioc a b).card : ℝ) * c b = c 0 := by nlinarith only [hlength]
  field_simp [(order_pos F E b).ne']
  linear_combination (c b - 1) * he

/-- At nonnegative integral arguments the inverse Herbrand index is at least the argument. -/
theorem int_le_inverseHerbrand (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → φ (p n : ℝ) = (n : ℝ))
    (n : ℕ) : (n : ℤ) ≤ p (n : ℤ) := by
  have hm := strictMonoOn_integer_inverse F E p hp
  induction n with
  | zero =>
    have h0 : φ ((0 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      simpa only [Int.cast_zero] using herbrandPhi_of_mem_Icc_neg_one_zero F E 0 (by norm_num)
    have h := (herbrandPhi_strictMono F E).injective ((hp 0 (by omega)).trans h0.symm)
    have hh : p 0 = 0 := by exact_mod_cast h
    simp [hh]
  | succ n ih =>
    have hlt : p (n : ℤ) < p ((n + 1 : ℕ) : ℤ) :=
      hm (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    omega

/-- Sum a family over the consecutive lower-index blocks delimited by integral upper indices. -/
theorem sum_Ioc_eq_sum_upper_intervals (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → φ (p n : ℝ) = (n : ℝ))
    (d : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioc (p ((i : ℤ) - 1)) (p (i : ℤ)), d j) =
      ∑ j ∈ Finset.Ioc (-1) (p ((n : ℤ) - 1)), d j := by
  have hm := (strictMonoOn_integer_inverse F E p hp).monotoneOn
  have hneg := integer_inverse_neg_one F E p hp
  induction n with
  | zero => simp [hneg]
  | succ n ih =>
    have ha : -1 ≤ p ((n : ℤ) - 1) := by
      rw [← hneg]
      exact hm Set.self_mem_Ici (Set.mem_Ici.mpr (by omega)) (by omega)
    have hab : p ((n : ℤ) - 1) ≤ p (n : ℤ) :=
      hm (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    rw [Finset.sum_range_succ, ih, sum_Ioc_append d ha hab,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]

end HerbrandIntervals

theorem lower_ramification_sum_over_upper_interval
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    (ψ : ℤ → ℤ) (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ))

    (hbreak : ∀ x : ℝ, inverseHerbrandHasBreak (psi (herbrandPhiHomeomorph F E)) x →
      ∃ m : ℤ, x = (m : ℝ))

    (i : ℕ) :
    let V := ramificationFiltration F E
    let W := upperRamification V ψ
    (∑ j ∈ Finset.Ioc (ψ ((i : ℤ) - 1)) (ψ (i : ℤ)),
      ((Nat.card (V j) : ℝ) - 1)) =
      (Nat.card (V 0) : ℝ) * (1 - 1 / (Nat.card (W (i : ℤ)) : ℝ)) := by
  exact lower_ramification_sum_over_upper_interval_proof F E ψ hψ hbreak i

end NumberFieldText.Ch17
