/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Algebra.CharP.Frobenius
public import NumberFields_Keune_2023.Ch10.Definition_10_18
public import NumberFields_Keune_2023.Ch10.Remark_10_16_Ultrametric

/-! # Proposition 10.6 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K]

theorem prop17_intCast_le_one_of_exists_two_le (v : AbsoluteValue K ℝ)
    (h : ∃ n : ℕ, 2 ≤ n ∧ v (n : K) ≤ 1) : ∀ n : ℤ, v (n : K) ≤ 1 := by
  obtain ⟨b, hb, hvb⟩ := h
  rcases CharP.exists' K with hzero | ⟨p, hp, hchar⟩
  · letI := hzero
    let j := algebraMap ℚ K
    let w : AbsoluteValue ℚ ℝ := v.comp j.injective
    have wnat (n : ℕ) : w n = v (n : K) := by
      change v (j n) = _
      rw [map_natCast]
    have hnat : ∀ n : ℕ, v (n : K) ≤ 1 := by
      by_contra H
      have H' : ¬ ∀ n : ℕ, w n ≤ 1 := by simpa only [wnat] using H
      have hlt := Rat.AbsoluteValue.one_lt_of_not_bounded H' hb
      exact (not_lt_of_ge hvb) (by simpa only [wnat] using hlt)
    intro z
    cases z with
    | ofNat n =>
      change v ((n : ℤ) : K) ≤ 1
      rw [Int.cast_natCast]
      exact hnat n
    | negSucc n =>
      rw [Int.cast_negSucc, v.map_neg]
      exact hnat (n+1)
  · letI := hp
    letI := hchar
    intro z
    have hz : (z : K) ^ p = (z : K) := map_intCast (frobenius K p) z
    by_contra! hlt
    have hpow := lt_self_pow₀ hlt hp.out.one_lt
    rw [← map_pow, hz] at hpow
    exact hpow.false

theorem prop17_exists_two_le_of_intCast_le_one (v : AbsoluteValue K ℝ)
    (h : ∀ n : ℤ, v (n : K) ≤ 1) : ∃ n : ℕ, 2 ≤ n ∧ v (n : K) ≤ 1 := by
  exact ⟨2, le_rfl, by simpa using h 2⟩

theorem prop17_intCast_le_one_iff_exists_two_le (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    (∀ n : ℤ, v (n : K) ≤ 1) ↔ ∃ n : ℕ, 2 ≤ n ∧ v (n : K) ≤ 1 := ⟨v.prop17_exists_two_le_of_intCast_le_one, v.prop17_intCast_le_one_of_exists_two_le⟩

theorem prop17_intCast_le_one_iff_ultrametric (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    (∀ n : ℤ, v (n : K) ≤ 1) ↔ _root_.IsNonarchimedean (⇑v) := (ultrametric_iff_intCast_le_one hv).symm

theorem prop17_intCast_le_one_iff_exists_two_le_and_ultrametric (v : AbsoluteValue K ℝ)
    (hv : v.IsNontrivial) :
    (∀ n : ℤ, v (n : K) ≤ 1) ↔
      (∃ n : ℕ, 2 ≤ n ∧ v (n : K) ≤ 1) ∧ _root_.IsNonarchimedean (⇑v) := by
  exact ⟨fun h => ⟨(v.prop17_intCast_le_one_iff_exists_two_le hv).mp h,
    (v.prop17_intCast_le_one_iff_ultrametric hv).mp h⟩,
    fun h => (v.prop17_intCast_le_one_iff_exists_two_le hv).mpr h.1⟩

end AbsoluteValue
