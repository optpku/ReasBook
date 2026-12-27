/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_92
public import NumberFields_Keune_2023.Ch9.Proposition_9_144_ConjGaussSum
public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

noncomputable section

namespace DirichletCharacter

open AddChar

variable {N : ℕ} [NeZero N]

theorem fourierCoeff_eq_conjGaussSum_mul_char (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (k : ℤ) :
    ∑ a : ZMod N, χ⁻¹ a * (ZMod.stdAddChar.mulShift (-(k : ZMod N))) a =
      Primitive.conjGaussSum ⟨N, χ, hprim, NeZero.ne N⟩ * χ k := by
  have h := congrArg (star : ℂ → ℂ)
    (gaussSum_mulShift_of_isPrimitive (e := ZMod.stdAddChar) hprim (k : ZMod N))
  change _ = star (gaussSum χ ZMod.stdAddChar) * χ (k : ZMod N)
  simpa only [gaussSum, star_sum, star_mul, ← MulChar.star_apply,
    MulChar.star_eq_inv, inv_inv, AddChar.mulShift_apply, neg_mul, mul_neg,
    AddChar.map_neg_eq_conj, starRingEnd_apply, mul_comm] using h

theorem tendsto_conjGaussSum_inv_mul_fourierPartialSums (χ : DirichletCharacter ℂ N)
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    Filter.Tendsto (fun M : ℕ ↦
      (Primitive.conjGaussSum ⟨N, χ, hprim, NeZero.ne N⟩)⁻¹ *
        ∑ n : ZMod N, χ⁻¹ n * ∑ k ∈ Finset.Icc 1 M,
          (ZMod.stdAddChar.mulShift (-(k : ZMod N))) n / (k : ℂ))
      Filter.atTop (nhds (LFunction χ 1)) := by
  have ht : Filter.Tendsto
      (fun M : ℕ => ∑ k ∈ Finset.range M, LSeries.term (fun n : ℕ => χ n) 1 k)
      Filter.atTop (nhds (LFunction χ 1)) := by
    apply tendsto_sum_range_LSeries_of_ne_one hne
    norm_num
  have hs := (Filter.tendsto_add_atTop_iff_nat 1).2 ht
  refine hs.congr' (Filter.Eventually.of_forall fun M => ?_)
  have hr : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  have hf := fourierCoeff_eq_conjGaussSum_mul_char χ hprim (k : ℤ)
  simp only [Int.cast_natCast] at hf
  rw [← Finset.mul_sum]
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [hf, inv_mul_cancel_left₀
    (Primitive.conjGaussSum_ne_zero ⟨N, χ, hprim, NeZero.ne N⟩)]
  simp [hk0]

end DirichletCharacter

end
