/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Lemma 16.50 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace IsCyclotomicExtension.Rat.Three

variable {K : Type u} [Field K] [CharZero K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

theorem existsUnique_mul_congr_mod_three {α : 𝓞 K} (hα : ¬ (1 - hζ.toInteger) ∣ α) :
    ∃! ξ : rootsOfUnity 6 (𝓞 K),
      (3 : 𝓞 K) ∣ ((ξ : (𝓞 K)ˣ) : 𝓞 K) * α - 1 := by
  let t : 𝓞 K := hζ.toInteger
  let l : 𝓞 K := t - 1
  have ht : t ^ 3 = 1 := hζ.toInteger_cube_eq_one
  have he : t ^ 2 + t + 1 = 0 := eta_sq_add_eta_add_one hζ
  have ht6 : t ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, ht, one_pow]
  have hl : (3 : 𝓞 K) ∣ l ^ 2 := by
    refine ⟨-t, ?_⟩
    dsimp [l]
    linear_combination he
  have hd : (1 - t) ∣ (3 : 𝓞 K) := by
    refine ⟨t + 2, ?_⟩
    linear_combination he
  have hn : ¬ (3 : 𝓞 K) ∣ 1 := by
    intro h
    exact hα (hd.trans (h.trans (one_dvd α)))
  have hr (a : 𝓞 K) : l ∣ a ∨ l ∣ a - 1 ∨ l ∣ a + 1 := by
    exact lambda_dvd_or_dvd_sub_one_or_dvd_add_one hζ a
  have hs : ∃ s : 𝓞 K, s ^ 6 = 1 ∧ l ∣ s * α - 1 := by
    rcases hr α with h | h | h
    · exfalso
      apply hα
      change (1 - t) ∣ α
      rw [← neg_sub t 1, neg_dvd]
      exact h
    · exact ⟨1, one_pow _, by simpa using h⟩
    · refine ⟨-1, by norm_num, ?_⟩
      simpa only [neg_one_mul, ← neg_add', dvd_neg] using h
  obtain ⟨s, hs6, hsy⟩ := hs
  obtain ⟨y, hy⟩ := hsy
  have hz : ∃ z : 𝓞 K, z ^ 6 = 1 ∧ l ^ 2 ∣ z * (1 + l * y) - 1 := by
    rcases hr y with h | h | h
    · obtain ⟨x, hx⟩ := h
      refine ⟨1, one_pow _, x, ?_⟩
      linear_combination l * hx
    · obtain ⟨x, hx⟩ := h
      have h0 : t ^ 2 * (1 + l) = 1 := by
        dsimp [l]
        linear_combination ht
      refine ⟨t ^ 2, ?_, t ^ 2 * x, ?_⟩
      · rw [← pow_mul, Nat.mul_comm, pow_mul, ht6, one_pow]
      · linear_combination h0 + t ^ 2 * l * hx
    · obtain ⟨x, hx⟩ := h
      refine ⟨t, ht6, t * x - 1, ?_⟩
      have h0 : t * (1 - l) - 1 = -(l ^ 2) := by
        dsimp [l]
        ring
      linear_combination h0 + t * l * hx
  obtain ⟨z, hz6, hz⟩ := hz
  let a := z * s
  have ha6 : a ^ 6 = 1 := by
    dsimp [a]
    rw [mul_pow, hz6, hs6, one_mul]
  have ha : (3 : 𝓞 K) ∣ a * α - 1 := by
    have hy' : s * α = 1 + l * y := by linear_combination hy
    dsimp [a]
    rw [mul_assoc, hy']
    exact hl.trans hz
  have small (x : 𝓞 K) (hx : x ^ 6 = 1) (hc : (3 : 𝓞 K) ∣ x - 1) : x = 1 := by
    obtain ⟨b, hb⟩ := hc
    have hf : (x ^ 3 - 1) * (x ^ 3 + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hf with h | h
    · have hg : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hg with h1 | h1
      · exact sub_eq_zero.mp h1
      · exfalso
        apply hn
        refine ⟨-b - b ^ 2, ?_⟩
        apply mul_left_cancel₀ (show (3 : 𝓞 K) ≠ 0 by norm_num)
        linear_combination h1 - (x + 2 + 3 * b) * hb
    · exfalso
      apply hn
      refine ⟨1 + b * (x ^ 2 + x + 1), ?_⟩
      linear_combination -h + (x ^ 2 + x + 1) * hb
  let w : (𝓞 K)ˣ := ⟨a, a ^ 5, by simpa [pow_succ, mul_comm] using ha6, by simpa [pow_succ] using ha6⟩
  have hw : w ^ 6 = 1 := by
    apply Units.ext
    simpa [w] using ha6
  let ξ : rootsOfUnity 6 (𝓞 K) := ⟨w, hw⟩
  refine ⟨ξ, ha, ?_⟩
  intro ξ' hξ'
  let v : 𝓞 K := (ξ'.val : 𝓞 K)
  have hv6 : v ^ 6 = 1 := by
    have h : ξ'.val ^ 6 = 1 := ξ'.property
    simpa [v] using congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) h
  have hv : (3 : 𝓞 K) ∣ v * α - 1 := hξ'
  have hva : (3 : 𝓞 K) ∣ v - a := by
    have h := dvd_sub (dvd_mul_of_dvd_right hv a) (dvd_mul_of_dvd_right ha v)
    convert h using 1
    ring
  have hx : (v * a ^ 5) ^ 6 = 1 := by
    rw [mul_pow, hv6, ← pow_mul, Nat.mul_comm, pow_mul, ha6]
    simp
  have hc : (3 : 𝓞 K) ∣ v * a ^ 5 - 1 := by
    have h := dvd_mul_of_dvd_left hva (a ^ 5)
    convert h using 1
    linear_combination ha6
  have h1 := small _ hx hc
  have heq : v = a := by
    calc
      v = v * a ^ 6 := by rw [ha6, mul_one]
      _ = v * a ^ 5 * a := by ring
      _ = a := by rw [h1, one_mul]
  exact Subtype.ext (Units.ext heq)

theorem rootsOfUnity_six_eq_top : rootsOfUnity 6 (𝓞 K) = ⊤ := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : K, IsPrimitiveRoot ζ 3 := by
    exact IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
      (show (3 : ℕ) ∈ ({3} : Set ℕ) by simp) (by decide)
  have ht : hζ.toInteger ^ 3 = 1 := hζ.toInteger_cube_eq_one
  have ht6 : hζ.toInteger ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, ht, one_pow]
  have ht12 : (hζ.toInteger ^ 2) ^ 6 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ht6, one_pow]
  apply top_unique
  intro u _
  change u ^ 6 = 1
  apply Units.ext
  have hu : (u : 𝓞 K) ^ 6 = 1 := by
    have hu := Units.mem hζ u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h | h | h | h | h | h
    · rw [h]
      simp
    · rw [h]
      change (-1 : 𝓞 K) ^ 6 = 1
      norm_num
    · rw [h]
      exact ht6
    · rw [h]
      change (-hζ.toInteger) ^ 6 = 1
      rw [neg_pow, ht6]
      norm_num
    · rw [h]
      exact ht12
    · rw [h]
      change (-(hζ.toInteger ^ 2)) ^ 6 = 1
      rw [neg_pow, ht12]
      norm_num
  simpa using hu

theorem rootsOfUnityMapQuot_bijective :
    Function.Bijective (Ideal.rootsOfUnityMapQuot (Ideal.span {(3 : 𝓞 K)}) 6) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : K, IsPrimitiveRoot ζ 3 := by
    exact IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
      (show (3 : ℕ) ∈ ({3} : Set ℕ) by simp) (by decide)
  let t : 𝓞 K := hζ.toInteger
  have he : t ^ 2 + t + 1 = 0 := eta_sq_add_eta_add_one hζ
  have hd : (1 - t) ∣ (3 : 𝓞 K) := by
    refine ⟨t + 2, ?_⟩
    linear_combination he
  have hn : ¬ (3 : 𝓞 K) ∣ 1 := by
    intro h
    have h' := map_dvd (Algebra.norm ℤ (S := 𝓞 K)) h
    rw [show (3 : 𝓞 K) = algebraMap ℤ (𝓞 K) 3 by norm_num, Algebra.norm_algebraMap, map_one] at h'
    have hp : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
    have h3 : (3 : ℤ) ∣ 1 := (dvd_pow_self 3 hp.ne').trans h'
    norm_num at h3
  have hl : ¬ (1 - t) ∣ (1 : 𝓞 K) := by
    intro h
    have h3 : (3 : 𝓞 K) ∣ (1 - t) ^ 2 := by
      refine ⟨-t, ?_⟩
      linear_combination he
    apply hn
    exact h3.trans (by simpa using pow_dvd_pow_of_dvd h 2)
  let I : Ideal (𝓞 K) := Ideal.span {(3 : 𝓞 K)}
  let q := Ideal.Quotient.mk I
  let f := Ideal.rootsOfUnityMapQuot I 6
  have hq (a b : 𝓞 K) : (3 : 𝓞 K) ∣ a - b ↔ q a = q b := by
    change _ ↔ Ideal.Quotient.mk I a = Ideal.Quotient.mk I b
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.symm
  have hf (x : rootsOfUnity 6 (𝓞 K)) : (↑(f x) : 𝓞 K ⧸ I) = q (x.val : 𝓞 K) := by
    exact Ideal.rootsOfUnityMapQuot_apply I 6 x.property
  change Function.Bijective f
  constructor
  · intro x y hxy
    have hker : f (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have hc : (3 : 𝓞 K) ∣ (((x * y⁻¹).val : 𝓞 K) * 1 - 1) := by
      rw [mul_one, hq, ← hf, hker, map_one]
      rfl
    have hone : (3 : 𝓞 K) ∣ (((1 : rootsOfUnity 6 (𝓞 K)).val : 𝓞 K) * 1 - 1) := by simp
    have hu := existsUnique_mul_congr_mod_three hζ (α := 1) hl
    have heq : x * y⁻¹ = 1 := hu.unique hc hone
    exact mul_inv_eq_one.mp heq
  · intro u
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : 𝓞 K ⧸ I)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u : 𝓞 K ⧸ I)
    change q a = _ at ha
    change q b = _ at hb
    have hab : (3 : 𝓞 K) ∣ a * b - 1 := by
      rw [hq, map_mul, ha, hb, map_one]
      exact u.inv_val
    have hna : ¬ (1 - t) ∣ a := by
      intro h
      apply hl
      have h' := dvd_sub (dvd_mul_of_dvd_left h b) (hd.trans hab)
      simpa only [sub_sub_cancel] using h'
    obtain ⟨x, hx, _⟩ := existsUnique_mul_congr_mod_three hζ (α := a) hna
    refine ⟨x, ?_⟩
    have hprod : f x * u⁻¹ = 1 := by
      apply Units.ext
      change (↑(f x) : 𝓞 K ⧸ I) * ↑(u⁻¹) = 1
      rw [hf, ← ha, ← map_mul, ← map_one q]
      exact (hq _ _).mp hx
    exact mul_inv_eq_one.mp hprod

end IsCyclotomicExtension.Rat.Three
