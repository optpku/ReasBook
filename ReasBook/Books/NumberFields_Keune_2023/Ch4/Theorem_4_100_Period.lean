/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Finite
public import NumberFields_Keune_2023.Ch4.Definition_4_101
public import NumberFields_Keune_2023.Ch4.Proposition_4_96_EventualPeriodic
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

open Function

set_option maxHeartbeats 1600000 in
lemma cf_preserve {x : ℝ} (h : IsReduced x) :
    IsReduced (Real.gaussMap x) := by
  rcases h with ⟨hq, hx, _, hc⟩
  obtain ⟨hq', hconj⟩ := cf_step hq
  have hfloor : (1 : ℤ) ≤ ⌊x⌋ :=
    Int.le_floor.mpr (by simpa using hx.le)
  have hfloor' : (1 : ℝ) ≤ (⌊x⌋ : ℝ) := by
    exact_mod_cast hfloor
  have hne : x ≠ (⌊x⌋ : ℝ) :=
    (cf_irr hq).ne_int ⌊x⌋
  have hpos : 0 < x - (⌊x⌋ : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) (Ne.symm hne))
  have hlt : x - (⌊x⌋ : ℝ) < 1 := by
    linarith [Int.lt_floor_add_one x]
  have hneg : conj x - (⌊x⌋ : ℝ) < -1 := by
    linarith
  have hneg' : conj x - (⌊x⌋ : ℝ) < 0 := by
    linarith
  refine ⟨hq', ?_, ?_, ?_⟩
  · change 1 < (x - (⌊x⌋ : ℝ))⁻¹
    rw [← one_div, lt_div_iff₀ hpos]
    simpa using hlt
  · rw [hconj, ← one_div, lt_div_iff_of_neg hneg']
    linarith
  · rw [hconj, ← one_div]
    exact div_neg_of_pos_of_neg zero_lt_one hneg'

lemma cf_red_iter {x : ℝ} (h : IsReduced x) (n : ℕ) :
    IsReduced ((Real.gaussMap^[n]) x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact cf_preserve ih

set_option maxHeartbeats 1600000 in
lemma cf_return {x : ℝ} (h : IsReduced x) :
    ∃ n : ℕ, 0 < n ∧ (Real.gaussMap^[n]) x = x := by
  have hinj : ∀ {a b : ℝ}, IsReduced a → IsReduced b →
      Real.gaussMap a = Real.gaussMap b → a = b := by
    intro a b ha hb hab
    rcases ha with ⟨hqa, ha₁, ha₂, ha₃⟩
    rcases hb with ⟨hqb, hb₁, hb₂, hb₃⟩
    have hp : ContinuedFraction.pairStep (a, conj a) =
        ContinuedFraction.pairStep (b, conj b) := by
      change (Real.gaussMap a, (conj a - (⌊a⌋ : ℝ))⁻¹) =
        (Real.gaussMap b, (conj b - (⌊b⌋ : ℝ))⁻¹)
      rw [← (cf_step hqa).2, ← (cf_step hqb).2, hab]
    have hp' : (a, conj a) = (b, conj b) :=
      ContinuedFraction.injOn_pairStep
        (show (a, conj a) ∈ {p : ℝ × ℝ |
          1 < p.1 ∧ -1 < p.2 ∧ p.2 < 0} from ⟨ha₁, ha₂, ha₃⟩)
        (show (b, conj b) ∈ {p : ℝ × ℝ |
          1 < p.1 ∧ -1 < p.2 ∧ p.2 < 0} from ⟨hb₁, hb₂, hb₃⟩)
        hp
    exact congrArg Prod.fst hp'
  obtain ⟨D, hD⟩ := cf_rel_iter h.isQuadratic
  let S : Set ℝ := {z : ℝ | ∃ y : ℝ,
    1 < z ∧ -1 < y ∧ y < 0 ∧ cfRel D z y}
  have hS : S.Finite := cf_finite D
  letI : Fintype S := hS.fintype
  let f : ℕ → S := fun n =>
    ⟨(Real.gaussMap^[n]) x, by
      rcases cf_red_iter h n with ⟨_, h₁, h₂, h₃⟩
      exact ⟨conj ((Real.gaussMap^[n]) x), h₁, h₂, h₃, hD n⟩⟩
  have hrepeat : ∃ i j : ℕ, i < j ∧ f i = f j := by
    by_contra hno
    have hf : Function.Injective f := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim (hno ⟨i, j, hlt, hij⟩)
      · exact heq
      · exact False.elim (hno ⟨j, i, hgt, hij.symm⟩)
    haveI : Finite ℕ := Finite.of_injective f hf
    exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
      (Set.toFinite _)
  have hcancel : ∀ k d : ℕ,
      (Real.gaussMap^[k + d]) x = (Real.gaussMap^[k]) x →
      (Real.gaussMap^[d]) x = x := by
    intro k
    induction k with
    | zero =>
      intro d he
      simpa using he
    | succ k ih =>
      intro d he
      rw [Nat.succ_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at he
      exact ih d (hinj (cf_red_iter h (k + d)) (cf_red_iter h k) he)
  obtain ⟨i, j, hij, he⟩ := hrepeat
  have he' : (Real.gaussMap^[i]) x = (Real.gaussMap^[j]) x :=
    congrArg Subtype.val he
  refine ⟨j - i, Nat.sub_pos_of_lt hij, hcancel i (j - i) ?_⟩
  rw [Nat.add_sub_of_le hij.le]
  exact he'.symm

lemma cf_pure {x : ℝ} (h : IsReduced x) :
    ContinuedFraction.HasPurelyPeriodicExpansion x := by
  obtain ⟨n, hn, hret⟩ := cf_return h
  refine ⟨n, hn, ?_⟩
  intro k
  change ⌊(Real.gaussMap^[k + n]) x⌋ =
    ⌊(Real.gaussMap^[k]) x⌋
  rw [Function.iterate_add_apply, hret]

lemma cf_period {x : ℝ} (h : IsQuadratic x) :
    ContinuedFraction.HasEventuallyPeriodicExpansion x := by
  rw [ContinuedFraction.hasEventuallyPeriodicExpansion_iff_exists_hasPurelyPeriodicExpansion]
  obtain ⟨n, h₁, h₂, h₃⟩ := cf_event h
  exact ⟨n, cf_pure ⟨cf_iter h n, h₁, h₂, h₃⟩⟩

end RealQuadratic
