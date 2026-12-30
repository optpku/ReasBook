/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_3_1.ch6_sec6_3_1_example_6_23

/-! The inequality in Example 6.23 fails even if one drops the sign
condition from the definition of a valid function. Two copies of the
second breakpoint and one balancing term suffice throughout the range. -/

namespace Fig68

variable {t f : ℝ}

theorem pi1_peak_bound (ht : 0 < t) (large : 1/2+t < f) (hf : f < 1) (u : ℝ) :
    example_6_23_pi1 t f u ≤ (1/2)/(1-f+t) := by
  have ha : 0 < 1-f := by linarith
  have hp := add_pos ha ht
  have hM : 1 < (1/2)/(1-f+t) := (lt_div_iff₀ hp).mpr (by linarith)
  have hd : (t/2)/(1-f+t) = (1/2)/(1-f+t)*t := by ring
  have he : (1/2)/(1-f+t)*(1-f+t) = 1/2 := div_mul_cancel₀ _ hp.ne'
  rw [example_6_23_pi1_apply]
  split_ifs with h₁ h₂ h₃
  · exact le_trans ((div_le_iff₀ ha).mpr (by linarith)) hM.le
  · exact le_trans ((div_le_iff₀ ht).mpr (by linarith)) hM.le
  · apply (div_le_iff₀ ha).mpr
    linarith
  · apply (div_le_iff₀ ht).mpr
    linarith

theorem pi1_three_terms (ht : 0 < t) (large : 1/2+t < f) (hf : f < 1) :
    let r := 1-f+(t/2)/(1-f+t)
    2 * example_6_23_pi1 t f r + example_6_23_pi1 t f (-f-2*r) < 1 := by
  intro r
  have ha : 0 < 1-f := by linarith
  have hp := add_pos ha ht
  have hd : 0 < (t/2)/(1-f+t) := by positivity
  have hi : (t/2)/(1-f+t) < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  have hr : example_6_23_pi1 t f r = 1 - (1/2)/(1-f+t) := by
    dsimp [r]
    rw [example_6_23_pi1_eq_on_Ico t f _ (by linarith) (by linarith),
      if_neg (by linarith), if_pos le_rfl]
    field_simp
    ring
  have hM : 1 < (1/2)/(1-f+t) := (lt_div_iff₀ hp).mpr (by linarith)
  linarith [pi1_peak_bound ht large hf (-f-2*r)]

/-- This assignment has total multiplicity three, including when its two
support labels coincide. Its shifted balance is zero. -/
theorem pi1_cut_violation (ht : 0 < t) (large : 1/2+t < f) (hf : f < 1) :
    let r := 1-f+(t/2)/(1-f+t)
    let x := Finsupp.single (fun _ : Fin 1 => r) (2 : ℤ) +
      Finsupp.single (fun _ : Fin 1 => -f-2*r) (1 : ℤ)
    x ∈ pure_integer_feasible_set (fun _ => f) ∧
    x.sum (fun u n => (n : ℝ) * example_6_23_pi1 t f (u 0)) < 1 := by
  classical
  intro r x
  constructor
  · refine mem_pure_integer_feasible_set_iff.mpr ⟨?_,?_⟩
    · intro s
      simp only [x, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> norm_num
    · refine mem_integerVectors_iff.mpr ⟨0,?_⟩
      funext i
      rw [pure_integer_balance_apply]
      unfold x
      rw [Finsupp.sum_add_index]
      · simp
      · simp
      · intros
        simp [add_mul]
  · unfold x
    rw [Finsupp.sum_add_index]
    · simpa [r, mul_comm] using pi1_three_terms ht large hf
    · simp
    · intros
      simp [add_mul]

/-- The exact range for the inequality alone, without any coefficient sign condition. -/
theorem pi1_cut_iff (ht : 0 < t) (htf : t < f) (hf : f < 1) :
    (∀ x ∈ pure_integer_feasible_set (fun _ : Fin 1 => f),
      1 ≤ x.sum (fun u n => (n : ℝ) * example_6_23_pi1 t f (u 0))) ↔ f ≤ 1/2+t := by
  constructor
  · intro h
    apply le_of_not_gt
    intro large
    have bad := pi1_cut_violation ht large hf
    exact bad.2.not_ge (h _ bad.1)
  · intro small x hx
    exact (pi1_minimal ht htf hf small).one_le_sum hx

end Fig68
