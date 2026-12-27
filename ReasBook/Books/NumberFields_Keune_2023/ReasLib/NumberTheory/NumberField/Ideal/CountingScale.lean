/-
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot, Yankun Wang

Adapted in part from Mathlib.NumberTheory.NumberField.Ideal.Asymptotics (mathlib v4.32.0).
The Number Fields development and adaptations are by Yankun Wang.
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingGrid
public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics

@[expose] public section

open Ideal Module NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Submodule
open scoped Pointwise nonZeroDivisors NumberField

namespace NumberField.Ideal

variable (K : Type*) [Field K] [NumberField K]

-- Adapted from Mathlib.NumberTheory.NumberField.Ideal.Asymptotics,
-- NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop_aux₁.
set_option maxHeartbeats 1600000 in
private theorem class_grid_aux₁ (C : ClassGroup (𝓞 K))
    (J : (Ideal (𝓞 K))⁰) (s : ℝ) (hJ : ClassGroup.mk0 J = C⁻¹) :
    Nat.card {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) ≤ s ∧ ClassGroup.mk0 I = C} =
    Nat.card {I : (Ideal (𝓞 K))⁰ //
      (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
      absNorm (I : Ideal (𝓞 K)) ≤ s * absNorm (J : Ideal (𝓞 K))} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
  have hpos : 0 < (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    have hn : absNorm (J : Ideal (𝓞 K)) ≠ 0 := by
      intro hz
      exact (nonZeroDivisors.ne_zero J.property) (absNorm_eq_zero_iff.mp hz)
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hprincipal : IsPrincipal ((J * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ↔
      ClassGroup.mk0 I = C := by
    rw [← ClassGroup.mk0_eq_one_iff (J * I).property, map_mul, hJ]
    rw [inv_mul_eq_one, eq_comm]
  change ((absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧ ClassGroup.mk0 I = C) ↔
    IsPrincipal ((J * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∧
    (absNorm ((J * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ≤
      s * absNorm (J : Ideal (𝓞 K))
  rw [hprincipal]
  change _ ↔ ClassGroup.mk0 I = C ∧
    (absNorm ((J : Ideal (𝓞 K)) * (I : Ideal (𝓞 K))) : ℝ) ≤
      s * absNorm (J : Ideal (𝓞 K))
  rw [map_mul, Nat.cast_mul, mul_comm s, mul_le_mul_iff_right₀ hpos, and_comm]

set_option maxHeartbeats 1600000 in
lemma class_grid (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (he : r ^ finrank ℚ K = (n : ℝ) * absNorm (J : Ideal (𝓞 K))) :
    Nat.card {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) ≤ n ∧ ClassGroup.mk0 I = C} *
      torsionOrder K =
    Nat.card {l : idealLattice K (FractionalIdeal.mk0 K J) //
      (l : mixedSpace K) ∈ r • normLeOne K} := by
  have hcast (a : ℕ) : a ≤ n ↔ (a : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.symm
  simp_rw [hcast]
  rw [class_grid_aux₁ K C J (n : ℝ) hJ, ← he,
    card_isPrincipal_dvd_norm_le (K := K) (J := J)]
  have hpow : 0 < r ^ finrank ℚ K := pow_pos hr _
  have hscale (y : mixedSpace K) :
      (r • y ∈ fundamentalCone K ∧
        mixedEmbedding.norm (r • y) ≤ r ^ finrank ℚ K) ↔
      y ∈ normLeOne K := by
    change (r • y ∈ fundamentalCone K ∧
      mixedEmbedding.norm (r • y) ≤ r ^ finrank ℚ K) ↔
      (y ∈ fundamentalCone K ∧ mixedEmbedding.norm y ≤ 1)
    rw [NumberField.mixedEmbedding.fundamentalCone.smul_mem_iff_mem hr.ne',
      mixedEmbedding.norm_smul, abs_of_pos hr]
    have hle : r ^ finrank ℚ K * mixedEmbedding.norm y ≤ r ^ finrank ℚ K ↔
        mixedEmbedding.norm y ≤ 1 := by
      simpa only [mul_one] using
        (mul_le_mul_iff_right₀ hpow :
          r ^ finrank ℚ K * mixedEmbedding.norm y ≤ r ^ finrank ℚ K * 1 ↔
            mixedEmbedding.norm y ≤ 1)
    rw [hle]
  have hmem (x : mixedSpace K) :
      x ∈ r • normLeOne K ↔
      x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ r ^ finrank ℚ K := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hscale y).mpr hy
    · intro hx
      refine ⟨r⁻¹ • x, (hscale (r⁻¹ • x)).mp ?_, smul_inv_smul₀ hr.ne' x⟩
      rw [smul_inv_smul₀ hr.ne']
      exact hx
  refine Nat.card_congr ?_
  exact
    { toFun := fun a ↦
        ⟨⟨a.val.val, a.val.property.2⟩,
          (hmem a.val.val).mpr ⟨a.val.property.1, a.property⟩⟩
      invFun := fun l ↦
        ⟨⟨l.val.val, ⟨((hmem l.val.val).mp l.property).1,
            l.val.property⟩⟩,
          ((hmem l.val.val).mp l.property).2⟩
      left_inv := fun a ↦ by
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := fun l ↦ by
        apply Subtype.ext
        apply Subtype.ext
        rfl }

end NumberField.Ideal

open Filter Topology Asymptotics

namespace NumberField.Ideal

set_option maxHeartbeats 1600000 in
lemma grid_to_rate (A : ℕ → ℕ) (G : ℝ → ℕ) (κ : ℝ) (d w b : ℕ)
    (hd : 0 < d) (hw : 0 < w) (hb : 0 < b)
    (hlim : Tendsto (fun n : ℕ => (A n : ℝ) / n) atTop (𝓝 κ))
    (he : ∀ (n : ℕ) (r : ℝ), 0 < r → r ^ d = (n : ℝ) * b →
      A n * w = G r)
    (hG : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r →
      |(G (2 * r) : ℝ) - (2 : ℝ) ^ d * G r| ≤ B * r ^ (d - 1)) :
    (fun n : ℕ => (A n : ℝ) - κ * n) =O[atTop]
      (fun n => (n : ℝ) ^ (1 - 1 / (d : ℝ))) := by
  obtain ⟨B, hB, hG'⟩ := hG
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := by positivity
  refine rate_of_dilation (fun n : ℕ => (A n : ℝ)) κ d hd hlim
    (B * (b : ℝ) ^ (1 - 1 / (d : ℝ))) (by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnb : (1 : ℝ) ≤ (n : ℝ) * b :=
    one_le_mul_of_one_le_of_one_le hnR hbR
  have hnb0 : (0 : ℝ) ≤ (n : ℝ) * b := mul_nonneg hn0 hb0
  let r : ℝ := ((n : ℝ) * b) ^ (1 / (d : ℝ))
  have hr1 : 1 ≤ r := by
    exact Real.one_le_rpow hnb (by positivity)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hrpow : r ^ d = (n : ℝ) * b := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnb0,
      div_mul_cancel₀ _ hdR.ne', Real.rpow_one]
  have h2rpow : (2 * r) ^ d = ((2 ^ d * n : ℕ) : ℝ) * b := by
    rw [mul_pow, hrpow]
    push_cast
    ring
  have he1 : (A n : ℝ) * w = (G r : ℝ) := by
    exact_mod_cast he n r hr0 hrpow
  have he2 : (A (2 ^ d * n) : ℝ) * w = (G (2 * r) : ℝ) := by
    exact_mod_cast he (2 ^ d * n) (2 * r) (by positivity) h2rpow
  have hexp : (1 / (d : ℝ)) * ((d - 1 : ℕ) : ℝ) =
      1 - 1 / (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one, mul_sub,
      div_mul_cancel₀ _ hdR.ne', mul_one]
  have hrbound : r ^ (d - 1) =
      (n : ℝ) ^ (1 - 1 / (d : ℝ)) *
        (b : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnb0, hexp,
      Real.mul_rpow hn0 hb0]
  change |(A (2 ^ d * n) : ℝ) - (2 : ℝ) ^ d * (A n : ℝ)| ≤ _
  calc
    |(A (2 ^ d * n) : ℝ) - (2 : ℝ) ^ d * (A n : ℝ)|
        ≤ |(A (2 ^ d * n) : ℝ) - (2 : ℝ) ^ d * (A n : ℝ)| *
            (w : ℝ) :=
      le_mul_of_one_le_right (abs_nonneg _) hwR
    _ = |(G (2 * r) : ℝ) - (2 : ℝ) ^ d * (G r : ℝ)| := by
      rw [← he2, ← he1, ← mul_assoc, ← sub_mul, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (w : ℝ) from Nat.cast_nonneg w)]
    _ ≤ B * r ^ (d - 1) := hG' r hr1
    _ = B * (b : ℝ) ^ (1 - 1 / (d : ℝ)) *
          (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      rw [hrbound]
      ring

end NumberField.Ideal
