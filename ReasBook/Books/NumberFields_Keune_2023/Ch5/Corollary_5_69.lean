/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import NumberFields_Keune_2023.Ch5.Lemma_5_68

/-! # Corollary 5.41 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

namespace NumberField

theorem pow_discr_bound_lt_unit_cube
    {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3)
    (hreal : InfinitePlace.nrRealPlaces K = 1) (σ : K →+* ℝ)
    (hdisc : (28 : ℝ) < |(discr K : ℝ)|)
    (ε η : (𝓞 K)ˣ) (hε : 1 < σ ((ε : 𝓞 K) : K))
    (hη : 1 < σ ((η : 𝓞 K) : K)) (k : ℕ) (hk : η = ε ^ k) :
    ((|(discr K : ℝ)| - 24) / 4) ^ k <
      σ ((η : 𝓞 K) : K) ^ 3 := by
  let φ : K →+* ℂ := Complex.ofRealHom.comp σ
  let w := InfinitePlace.mk φ
  have hw : w.IsReal := by
    apply InfinitePlace.isReal_mk_iff.mpr
    apply ComplexEmbedding.isReal_iff.mpr
    ext x
    simp [φ]
  have he : w ε = σ ((ε : 𝓞 K) : K) := by
    rw [show w ε = ‖φ (ε : K)‖ from rfl]
    change ‖((σ ((ε : 𝓞 K) : K) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hk] at hη
  have hexp : σ ((η : 𝓞 K) : K) = σ ((ε : 𝓞 K) : K) ^ k := by
    rw [hk]
    simp
  have hb := abs_discr_lt_four_mul_cube_add_twenty_four hdeg hreal hw (he.symm ▸ hε)
  rw [he] at hb
  have hh : (|(discr K : ℝ)| - 24) / 4 < σ ((ε : 𝓞 K) : K) ^ 3 := by linarith
  rw [hexp, ← pow_mul, mul_comm k 3, pow_mul]
  exact pow_lt_pow_left₀ hh (by linarith) hk0

end NumberField
