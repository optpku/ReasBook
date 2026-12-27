/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Lemma_9_145
public import NumberFields_Keune_2023.Ch9.Proposition_9_144
public import NumberFields_Keune_2023.Ch9.Definition_9_62
public import NumberFields_Keune_2023.Ch9.Proposition_9_144_ConjGaussSum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Theorem 9.72 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField Real

namespace DirichletCharacter

theorem LFunction_one_eq_conjGaussSum_inv_finiteSum {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    LFunction χ 1 =
      -(Primitive.conjGaussSum ⟨N, χ, hprim, NeZero.ne N⟩)⁻¹
          * ∑ n ∈ Finset.Icc 1 (N - 1),
              χ⁻¹ n * (Real.log (Real.sin (π * (n : ℝ) / (N : ℝ))) : ℂ)
        + Complex.I * π /
            ((N : ℂ) * Primitive.conjGaussSum ⟨N, χ, hprim, NeZero.ne N⟩)
          * ∑ n ∈ Finset.Icc 1 (N - 1), χ⁻¹ n * (n : ℂ) := by
  let G := Primitive.conjGaussSum ⟨N, χ, hprim, NeZero.ne N⟩
  let S := Finset.Icc 1 (N - 1)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  haveI : Nontrivial (ZMod N) := by
    by_contra h
    haveI : Subsingleton (ZMod N) := not_nontrivial_iff_subsingleton.mp h
    apply hne
    apply DFunLike.ext
    intro a
    rw [Subsingleton.elim a 1, map_one, map_one]
  have hz : χ⁻¹ (0 : ZMod N) = 0 :=
    MulChar.map_nonunit _ (not_isUnit_zero)
  have hi : χ⁻¹ ≠ 1 := by simpa using hne
  have hsum : ∑ a : ZMod N, χ⁻¹ a = 0 := by
    have hex : ∃ a : ZMod N, IsUnit a ∧ χ⁻¹ a ≠ 1 := by
      by_contra! h
      apply hi
      apply DFunLike.ext
      intro a
      by_cases ha : IsUnit a
      · obtain ⟨u, rfl⟩ := ha
        rw [h _ u.isUnit]
        simp
      · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha]
    obtain ⟨a, ha, ha1⟩ := hex
    obtain ⟨u, rfl⟩ := ha
    let e : ZMod N ≃ ZMod N :=
      { toFun := fun x => (u : ZMod N) * x
        invFun := fun x => (↑(u⁻¹) : ZMod N) * x
        left_inv := by intro x; simp [← mul_assoc]
        right_inv := by intro x; simp [← mul_assoc] }
    have hm : χ⁻¹ (u : ZMod N) * (∑ a : ZMod N, χ⁻¹ a) =
        ∑ a : ZMod N, χ⁻¹ a := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv e _ _ (fun a => (map_mul χ⁻¹ (u : ZMod N) a).symm)
    exact (mul_eq_zero.mp (show (χ⁻¹ (u : ZMod N) - 1) *
      (∑ a : ZMod N, χ⁻¹ a) = 0 by rw [sub_mul, hm, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr ha1)
  have reindex (f : ZMod N → ℂ) :
      (∑ a : ZMod N, χ⁻¹ a * f a) =
        ∑ n ∈ S, χ⁻¹ (n : ZMod N) * f (n : ZMod N) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod N)), hz, zero_mul, add_zero]
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a ha
      have ha0 := (Finset.mem_erase.mp ha).1
      have hlt := a.val_lt
      have hp : a.val ≠ 0 := by
        intro h
        apply ha0
        simpa [h] using (ZMod.natCast_zmod_val a).symm
      exact Finset.mem_Icc.mpr (by omega)
    · intro a ha b hb hab
      simpa using congrArg (fun m : ℕ => (m : ZMod N)) hab
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hlt : n < N := by omega
      have hv : (n : ZMod N).val = n := ZMod.val_natCast_of_lt hlt
      refine ⟨(n : ZMod N), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hv⟩
      intro he
      rw [he, ZMod.val_zero] at hv
      omega
    · intro a ha
      simp
  have hS : ∑ n ∈ S, χ⁻¹ (n : ZMod N) = 0 := by
    simpa [hsum] using (reindex (fun _ => 1)).symm
  let C : ℂ := -(Real.log 2 : ℂ) - Complex.I * (π : ℂ) / 2
  let A : ℂ := Complex.I * (π : ℂ) / (N : ℂ)
  let L : ℕ → ℂ := fun n => (Real.log (Real.sin (π * (n : ℝ) / (N : ℝ))) : ℂ)
  have hlim (n : ℕ) (hn : n ∈ S) : Filter.Tendsto
      (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M,
        (ZMod.stdAddChar.mulShift (-(k : ZMod N))) (n : ZMod N) / (k : ℂ))
      Filter.atTop (nhds (C - L n + A * (n : ℂ))) := by
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hn0 : 0 < n := by omega
    have hnN : n < N := by omega
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hnrN : (n : ℝ) < N := by exact_mod_cast hnN
    let x : ℝ := π * (n : ℝ) / (N : ℝ)
    have hx : 0 < x := div_pos (mul_pos Real.pi_pos hnr) hNR
    have hxπ : x < π := by
      exact (div_lt_iff₀ hNR).mpr (mul_lt_mul_of_pos_left hnrN Real.pi_pos)
    let θ : ℝ := 2 * π - 2 * x
    have hθ : 0 < θ := by dsimp [θ]; linarith
    have hθπ : θ < 2 * π := by dsimp [θ]; linarith
    have ht := tendsto_sum_exp_mul_I_div_natCast θ hθ hθπ
    have he (k : ℕ) : (ZMod.stdAddChar.mulShift (-(k : ZMod N))) (n : ZMod N) =
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [AddChar.mulShift_apply, show -(k : ZMod N) * (n : ZMod N) =
        (((-(k : ℤ)) * (n : ℤ) : ℤ) : ZMod N) by push_cast; rfl,
        ZMod.stdAddChar_coe]
      have harg : (2 : ℂ) * π * Complex.I *
          (((-(k : ℤ)) * (n : ℤ) : ℤ) : ℂ) / (N : ℂ) = (k : ℂ) * (θ : ℂ) * Complex.I - (k : ℂ) * (2 * π * Complex.I) := by
        dsimp [θ, x]
        push_cast
        ring
      rw [harg, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]
    have hv : ((-Real.log (2 * Real.sin (θ / 2)) : ℂ) +
        Complex.I * ((π : ℂ) / 2 - (θ : ℂ) / 2)) = C - L n + A * (n : ℂ) := by
      have hsin : Real.sin (θ / 2) = Real.sin x := by
        rw [show θ / 2 = π - x by dsimp [θ]; ring, Real.sin_pi_sub]
      rw [hsin, Real.log_mul (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hx hxπ).ne']
      dsimp [C, L, A, θ, x]
      push_cast
      ring
    rw [← hv]
    exact ht.congr' (Filter.Eventually.of_forall fun M =>
      Finset.sum_congr rfl fun k _ => by rw [he])
  have ht := tendsto_conjGaussSum_inv_mul_fourierPartialSums χ hprim hne
  have ht' : Filter.Tendsto
      (fun M : ℕ => G⁻¹ * ∑ n ∈ S, χ⁻¹ (n : ZMod N) *
        ∑ k ∈ Finset.Icc 1 M,
          (ZMod.stdAddChar.mulShift (-(k : ZMod N))) (n : ZMod N) / (k : ℂ))
      Filter.atTop (nhds (LFunction χ 1)) := by
    refine ht.congr' (Filter.Eventually.of_forall fun M => ?_)
    exact congrArg (fun z : ℂ => G⁻¹ * z) (reindex (fun a =>
      ∑ k ∈ Finset.Icc 1 M, (ZMod.stdAddChar.mulShift (-(k : ZMod N))) a / (k : ℂ)))
  have hu : Filter.Tendsto
      (fun M : ℕ => G⁻¹ * ∑ n ∈ S, χ⁻¹ (n : ZMod N) *
        ∑ k ∈ Finset.Icc 1 M,
          (ZMod.stdAddChar.mulShift (-(k : ZMod N))) (n : ZMod N) / (k : ℂ))
      Filter.atTop (nhds (G⁻¹ * ∑ n ∈ S, χ⁻¹ (n : ZMod N) *
        (C - L n + A * (n : ℂ)))) := by
    apply Filter.Tendsto.const_mul
    exact tendsto_finsetSum _ (fun n hn => (hlim n hn).const_mul _)
  rw [tendsto_nhds_unique ht' hu]
  have hd (n : ℕ) : χ⁻¹ (n : ZMod N) * (C - L n + A * (n : ℂ)) =
      χ⁻¹ (n : ZMod N) * C - χ⁻¹ (n : ZMod N) * L n +
        A * (χ⁻¹ (n : ZMod N) * (n : ℂ)) := by ring
  simp_rw [hd]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hS, zero_mul, ← Finset.mul_sum]
  change G⁻¹ * (0 - (∑ n ∈ S, χ⁻¹ (n : ZMod N) * L n) +
      A * ∑ n ∈ S, χ⁻¹ (n : ZMod N) * (n : ℂ)) =
    -G⁻¹ * (∑ n ∈ S, χ⁻¹ (n : ZMod N) * L n) +
      Complex.I * (π : ℂ) / ((N : ℂ) * G) *
        ∑ n ∈ S, χ⁻¹ (n : ZMod N) * (n : ℂ)
  dsimp [A]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Unfolding of the conjugate Gauss sum in the bridge spelling: the conjugate Gauss sum may be
written `starRingEnd ℂ` of the standard Gauss sum, the conjugation notation used elsewhere in
the chapter. -/
theorem LFunction_one_eq_conjGaussSum_inv_finiteSum_star {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    LFunction χ 1 =
      -(starRingEnd ℂ (gaussSum χ ZMod.stdAddChar))⁻¹
          * ∑ n ∈ Finset.Icc 1 (N - 1),
              χ⁻¹ n * (Real.log (Real.sin (π * (n : ℝ) / (N : ℝ))) : ℂ)
        + Complex.I * π /
            ((N : ℂ) * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar))
          * ∑ n ∈ Finset.Icc 1 (N - 1), χ⁻¹ n * (n : ℂ) := by
  simpa only [Primitive.conjGaussSum_def, starRingEnd_apply] using
    LFunction_one_eq_conjGaussSum_inv_finiteSum χ hprim hne

end DirichletCharacter

end
