/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_90_InfiniteContinuedFraction
public import NumberFields_Keune_2023.Ch4.Theorem_4_102_ContinuedFraction
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ContinuedFraction

private def tailDigits (a : ℕ → ℤ) (n : ℕ) : ℕ → ℤ := fun j ↦ a (n+j)

private theorem tailDigits_regular {a : ℕ → ℤ} (ha : ∀ n : ℕ, 0 < a (n+1)) (n j : ℕ) :
    0 < tailDigits a n (j+1) := ha (n+j)

private theorem value_tail_iterate (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n+1)) (n : ℕ) :
    (Real.gaussMap^[n]) (cfValue a)=cfValue (tailDigits a n) := by
  induction n with
  | zero =>
    change cfValue a = cfValue (tailDigits a 0)
    congr 1; funext i; simp [tailDigits]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Real.gaussMap_eq_inv_sub_floor,
      Int.floor_eq_iff.mpr ⟨(cfValue_mem_Ioo _ (tailDigits_regular ha n)).1.le,(cfValue_mem_Ioo _ (tailDigits_regular ha n)).2⟩,
      cfValue_tail _ (tailDigits_regular ha n)]
    simp only [add_sub_cancel_left,inv_inv]
    congr 1
    funext j; dsimp [tailDigits]; congr 1
    omega

private theorem exists_gauss_zero_of_rat (q : ℚ) : ∃ n : ℕ, (Real.gaussMap^[n]) (q:ℝ)=0 := by
  by_cases h : Int.fract q = 0
  · exact ⟨1,by change (Int.fract (q:ℝ))⁻¹ = 0; rw [←Rat.cast_fract,h]; simp⟩
  · let r := (Int.fract q)⁻¹
    have eq : (r:ℝ)=Real.gaussMap (q:ℝ) := by dsimp [r,Real.gaussMap]; push_cast; rfl
    obtain ⟨n,hn⟩ := exists_gauss_zero_of_rat r
    exact ⟨n+1,by rw [Function.iterate_succ_apply,←eq,hn]⟩
termination_by q.den
decreasing_by
  rw [Rat.den_inv_of_ne_zero h]
  have hn : 0≤(Int.fract q).num := Rat.num_nonneg.mpr (Int.fract_nonneg q)
  have hf := Int.fract_lt_one q
  rw [←Rat.num_div_den (Int.fract q),div_lt_iff₀ (by positivity : (0:ℚ)<(Int.fract q).den),one_mul,Rat.den_intFract] at hf
  exact_mod_cast (show ((Int.fract q).num.natAbs:ℤ)<(q.den:ℤ) by rw [Int.natAbs_of_nonneg hn]; exact_mod_cast hf)

private theorem gauss_tail_gt_one {x : ℝ} (hx : Irrational x) (n : ℕ) :
    1<(Real.gaussMap^[n+1]) x := by
  rw [Function.iterate_succ_apply',Real.gaussMap_eq_inv_sub_floor]
  have h := hx.gaussMap_iterate n
  let z := (Real.gaussMap^[n]) x
  have hz : (⌊z⌋:ℝ)<z := (Int.floor_le z).lt_of_ne fun he ↦ h ⟨⌊z⌋,by exact_mod_cast he⟩
  exact (one_lt_inv₀ (sub_pos.mpr hz)).mpr (by linarith [Int.lt_floor_add_one z])

theorem irrational_cfValue (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) :
    Irrational (cfValue a) := by
  rintro ⟨q,hq⟩
  obtain ⟨n,hn⟩ := exists_gauss_zero_of_rat q
  rw [hq,value_tail_iterate a ha] at hn
  have hp := cfValue_mem_Ioo _ (tailDigits_regular ha n)
  have hfloor := Int.floor_eq_iff.mpr ⟨hp.1.le,hp.2⟩
  rw [hn,Int.floor_zero] at hfloor
  have left := hp.1
  rw [hn,←hfloor] at left
  norm_num at left

theorem digits_pos {x : ℝ} (hx : Irrational x) : ∀ n : ℕ, 0 < digits x (n + 1) := by
  intro n
  change 0<⌊(Real.gaussMap^[n+1]) x⌋
  exact Int.le_floor.mpr (by simpa using (gauss_tail_gt_one hx n).le)

theorem digits_cfValue (a : ℕ → ℤ) (ha : ∀ n : ℕ, 0 < a (n + 1)) :
    digits (cfValue a) = a := by
  funext n
  change ⌊(Real.gaussMap^[n]) (cfValue a)⌋=_
  rw [value_tail_iterate a ha]
  exact Int.floor_eq_iff.mpr ⟨(cfValue_mem_Ioo _ (tailDigits_regular ha n)).1.le,(cfValue_mem_Ioo _ (tailDigits_regular ha n)).2⟩

theorem cfValue_digits {x : ℝ} (hx : Irrational x) : cfValue (digits x) = x := by
  have h : ofDigits (digits x)=GenContFract.of x := by
    apply GenContFract.ext
    · rw [ofDigits_h,digits_zero,GenContFract.of_h_eq_floor]
    · apply Stream'.Seq.ext
      intro n
      exact (of_s_get?_eq_some_digits hx n).symm
  apply (cfValue_eq_iff _ (digits_pos hx) x).mpr
  rw [h]; exact GenContFract.of_convergence x

end ContinuedFraction
