/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Digits
public import NumberFields_Keune_2023.Ch4.Example_4_117_Involution
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

set_option maxHeartbeats 1600000 in
lemma cf_invred {x : ℝ} (h : IsReduced x) :
    IsReduced (negInvConj x) := by
  rcases h with ⟨hq, hx, hy₁, hy₂⟩
  have hx₀ : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx₀
  have hyne : conj x ≠ 0 := ne_of_lt hy₂
  have hi : Irrational (negInvConj x) := by
    unfold negInvConj
    rw [neg_div, one_div]
    exact (cf_other hq).1.inv.neg
  obtain ⟨a, b, c, ha, hb, hc⟩ := cf_pair hq
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hc' : (c : ℝ) ≠ 0 := by
    rw [← hc]
    exact mul_ne_zero (mul_ne_zero ha' hxne) hyne
  have hc₀ : c ≠ 0 := by exact_mod_cast hc'
  have hb' : (c : ℝ) * (negInvConj x + (-1 / x)) =
      -(((-b : ℤ) : ℝ)) := by
    have hb'' : (b : ℝ) = -((a : ℝ) * (x + conj x)) := by
      linarith
    unfold negInvConj
    rw [← hc, Int.cast_neg, neg_neg, hb'']
    field_simp
    ring
  have hc'' : (c : ℝ) * negInvConj x * (-1 / x) = (a : ℝ) := by
    unfold negInvConj
    rw [← hc]
    field_simp
  obtain ⟨hq', hconj⟩ :=
    cf_of_pair (y := -1 / x) (a := c) (b := -b) (c := a)
      hi hc₀ hb' hc''
  refine ⟨hq', ?_, ?_, ?_⟩
  · unfold negInvConj
    rw [neg_div, ← div_neg]
    apply (lt_div_iff₀ (neg_pos.mpr hy₂)).2
    linarith
  · rw [hconj]
    apply (lt_div_iff₀ hx₀).2
    linarith
  · rw [hconj]
    apply (div_lt_iff₀ hx₀).2
    linarith

set_option maxHeartbeats 1600000 in
lemma cf_reverse_step {x : ℝ} (h : IsReduced x) :
    Real.gaussMap (negInvConj (Real.gaussMap x)) = negInvConj x ∧
    ⌊negInvConj (Real.gaussMap x)⌋ = ⌊x⌋ := by
  rcases h with ⟨hq, hx, hy₁, hy₂⟩
  have he : negInvConj (Real.gaussMap x) = (⌊x⌋ : ℝ) - conj x := by
    unfold negInvConj
    rw [(cf_step hq).2, div_inv_eq_mul]
    ring
  have hf : ⌊negInvConj (Real.gaussMap x)⌋ = ⌊x⌋ := by
    rw [he]
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  refine ⟨?_, hf⟩
  change (negInvConj (Real.gaussMap x) -
    (⌊negInvConj (Real.gaussMap x)⌋ : ℝ))⁻¹ = negInvConj x
  rw [hf, he]
  have hs : (⌊x⌋ : ℝ) - conj x - (⌊x⌋ : ℝ) = -conj x := by
    ring
  rw [hs, inv_neg]
  unfold negInvConj
  rw [neg_div, one_div]

set_option maxHeartbeats 1600000 in
lemma cf_reverse {x : ℝ} (h : IsReduced x) {n : ℕ} (hn : 0 < n)
    (hp : Function.Periodic (ContinuedFraction.digits x) n) (k : ℕ) :
    ContinuedFraction.digits (negInvConj x) k =
      ContinuedFraction.digits x ((n - 1 - k % n) % n) := by
  have hr : (Real.gaussMap^[n]) x = x :=
    cf_returns_digits (cf_irr h.isQuadratic) hp
  have hiter (j : ℕ) :
      (Real.gaussMap^[j]) (negInvConj x) =
        negInvConj ((Real.gaussMap^[n - j % n]) x) := by
    induction j with
    | zero =>
        simp only [Function.iterate_zero_apply, Nat.zero_mod,
          Nat.sub_zero, hr]
    | succ j ih =>
        have hj : j % n < n := Nat.mod_lt j hn
        have he : n - j % n = (n - 1 - j % n) + 1 := by
          omega
        have hm : (j + 1) % n = (j % n + 1) % n := by
          rw [Nat.mod_add_mod]
        change (Real.gaussMap^[j + 1]) (negInvConj x) =
          negInvConj ((Real.gaussMap^[n - (j + 1) % n]) x)
        rw [Function.iterate_succ_apply', ih, he,
          Function.iterate_succ_apply',
          (cf_reverse_step (cf_red_iter h (n - 1 - j % n))).1]
        by_cases hw : j % n + 1 = n
        · have hz : n - 1 - j % n = 0 := by omega
          rw [hm, hw, Nat.mod_self, Nat.sub_zero, hr, hz,
            Function.iterate_zero_apply]
        · have hlt : j % n + 1 < n := by omega
          have hs : n - (j % n + 1) = n - 1 - j % n := by
            omega
          rw [hm, Nat.mod_eq_of_lt hlt, hs]
  have hk : k % n < n := Nat.mod_lt k hn
  have hlt : n - 1 - k % n < n := by omega
  have he : n - k % n = (n - 1 - k % n) + 1 := by omega
  change ⌊(Real.gaussMap^[k]) (negInvConj x)⌋ =
    ⌊(Real.gaussMap^[(n - 1 - k % n) % n]) x⌋
  rw [hiter k, Nat.mod_eq_of_lt hlt, he,
    Function.iterate_succ_apply']
  exact (cf_reverse_step (cf_red_iter h (n - 1 - k % n))).2

end RealQuadratic
