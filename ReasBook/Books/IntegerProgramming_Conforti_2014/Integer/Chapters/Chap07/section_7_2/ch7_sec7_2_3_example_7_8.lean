/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_2.ch7_sec7_2_example_7_3
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_2.ch7_sec7_2_2_theorem_7_7

open SequenceIndependentLifting

section Example78

local notation "weights" => example_7_3_weights
local notation "capacity" => (22 : ℝ)
local notation "cover" => example_7_3_cover_set
local notation "ones" => (fun _ : Fin 7 ↦ (1 : ℝ))
local notation "rhs" => (3 : ℝ)
local notation "knapsack" => zero_one_knapsack_set weights capacity
local notation "profile" => lifting_profile weights capacity cover ones rhs

/-- In Example 7.8, every variable outside the cover `C = {1,2,3,4}` has residual weight `6`. -/
theorem example_7_8_weight_eq_six_of_not_mem_cover
    {j : Fin 7}
    (hj : j ∉ cover) :
    weights j = 6 := by
  fin_cases j <;> simp [example_7_3_cover_set, example_7_3_weights, example_7_3_weights_nat] at hj ⊢

/-- In Example 7.8, every cover weight is nonnegative, so the cover-side hypothesis of
Theorem 7.7 is satisfied. -/
theorem example_7_8_weight_nonneg_of_mem_cover
    {j : Fin 7}
    (hj : j ∈ cover) :
    0 ≤ weights j := by
  fin_cases j <;> simp [example_7_3_cover_set, example_7_3_weights, example_7_3_weights_nat] at hj ⊢

/-- Consequently, every residual weight occurring in the lifting step of Example 7.8 lies in the
interval `[0,22]` required by Theorem 7.7. -/
theorem example_7_8_weight_mem_Icc_of_not_mem_cover
    {j : Fin 7}
    (hj : j ∉ cover) :
    weights j ∈ Set.Icc (0 : ℝ) capacity := by
  rw [example_7_8_weight_eq_six_of_not_mem_cover hj]
  norm_num

/-- The base inequality of Example 7.8 is the cover inequality from Example 7.3, expressed via
the Section 7.2.2 owner `base_coefficients`. -/
theorem example_7_8_base_coefficients_eq :
    base_coefficients cover ones = lifted_cover_inequality_coeff cover 0 := by
  ext j
  by_cases hj : j ∈ cover <;> simp [base_coefficients, lifted_cover_inequality_coeff, hj]

/-- Equation (7.12), with λ = 3, breakpoints 5,12,18,22 and
ρ₁ = 2, ρ₂ = 1, ρ₃ = 0. The value at 12 is still 1, and at 18 still 2. -/
noncomputable def example_7_8_g (z : ℝ) : ℝ :=
  if z ≤ 5 then 0 else if z ≤ 7 then (z - 5)/2 else
  if z ≤ 12 then 1 else if z ≤ 13 then 2 - (13 - z)/2 else
  if z ≤ 18 then 2 else 3

set_option maxHeartbeats 3000000 in
theorem example_7_8_g_super : is_superadditive_on_Icc example_7_8_g capacity := by
  intro u v hu hv huv
  simp only [Set.mem_Icc] at hu hv huv
  unfold example_7_8_g
  grind (splits := 25) only

set_option maxHeartbeats 1500000 in
private lemma example_7_8_bound {z : ℝ} (hz : 0 ≤ z) {x : Fin 7 → ℝ}
    (hx : x ∈ zero_one_knapsack_set weights (capacity - z)) :
    base_coefficients cover ones ⬝ᵥ x + example_7_8_g z ≤ rhs := by
  obtain ⟨hb,hw⟩ := (mem_zero_one_knapsack_set_iff _ _ _).mp hx
  have hn (i : Fin 7) : 0 ≤ x i := by rcases hb i with h|h <;> simp [h]
  have ht : 0 ≤ 6 * x 4 + 6 * x 5 + 6 * x 6 := by
    have := hn 4
    have := hn 5
    have := hn 6
    positivity
  norm_num [Fin.sum_univ_succ, example_7_3_weights, example_7_3_weights_nat, dotProduct,
    base_coefficients, Finset.piecewise, example_7_3_cover_set] at hw ⊢
  rw [show (Fin.succ (2 : Fin 6)) = 3 by rfl, show (Fin.succ (2 : Fin 5)).succ = 4 by rfl,
      show (Fin.succ (2 : Fin 4)).succ.succ = 5 by rfl,
      show (Fin.succ (2 : Fin 3)).succ.succ.succ = 6 by rfl] at hw ⊢
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  unfold example_7_8_g
  grind (splits := 25) only

theorem example_7_8_base_valid :
    is_valid_inequality knapsack (base_coefficients cover ones) rhs := by
  rw [is_valid_inequality_iff]
  intro x hx
  simpa [example_7_8_g] using example_7_8_bound (z := 0) le_rfl (x := x) (by simpa using hx)

theorem example_7_8_g_le_profile {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) capacity) :
    example_7_8_g z ≤ profile z := by
  unfold lifting_profile
  apply le_sub_comm.mpr
  apply csSup_le
  · refine ⟨0, 0, ?_, fun _ _ => rfl, by simp⟩
    rw [mem_zero_one_knapsack_set_iff]
    exact ⟨fun _ => Or.inl rfl, by simpa using sub_nonneg.mpr hz.2⟩
  · rintro _ ⟨x,hx,_,rfl⟩
    exact le_sub_iff_add_le.mpr (example_7_8_bound hz.1 hx)

theorem example_7_8_profile_six : profile 6 = 1 := by
  have h : IsGreatest {r : ℝ | ∃ x : Fin 7 → ℝ,
      x ∈ zero_one_knapsack_set weights (capacity - 6) ∧
      (∀ j, j ∉ cover → x j = 0) ∧
      r = base_coefficients cover ones ⬝ᵥ x} 2 := by
    constructor
    · refine ⟨![1,1,0,0,0,0,0], ?_, ?_, ?_⟩
      · rw [mem_zero_one_knapsack_set_iff]
        constructor
        · intro j
          fin_cases j <;> simp
        · norm_num [Fin.sum_univ_succ, example_7_3_weights, example_7_3_weights_nat, dotProduct]
      · intro j
        fin_cases j <;> simp [example_7_3_cover_set]
      · norm_num [dotProduct, Fin.sum_univ_succ, base_coefficients, Finset.piecewise, example_7_3_cover_set]
    · rintro r ⟨x,hx,hc,rfl⟩
      rw [mem_zero_one_knapsack_set_iff] at hx
      obtain ⟨hb,hw⟩ := hx
      have h4 := hc 4 (by decide)
      have h5 := hc 5 (by decide)
      have h6 := hc 6 (by decide)
      norm_num [Fin.sum_univ_succ, example_7_3_weights, example_7_3_weights_nat, dotProduct,
        base_coefficients, Finset.piecewise, example_7_3_cover_set,h4,h5,h6] at hw ⊢
      rw [show (Fin.succ (2 : Fin 6)) = 3 by rfl, show (Fin.succ (2 : Fin 5)).succ = 4 by rfl,
        show (Fin.succ (2 : Fin 4)).succ.succ = 5 by rfl, show (Fin.succ (2 : Fin 3)).succ.succ.succ = 6 by rfl] at hw ⊢
      norm_num [h4,h5,h6] at hw ⊢
      rcases hb 0 with h0|h0 <;> rcases hb 1 with h1|h1 <;>
        rcases hb 2 with h2|h2 <;> rcases hb 3 with h3|h3 <;>
        norm_num [h0,h1,h2,h3] at ⊢ <;> norm_num [h0,h1,h2,h3] at hw
  unfold lifting_profile
  rw [h.csSup_eq]
  norm_num

theorem example_7_8_g_six : example_7_8_g 6 = 1 / 2 := by norm_num [example_7_8_g]

theorem example_7_8_lifted_coefficients_eq :
    lifted_coefficients cover ones weights example_7_8_g = example_7_3_fractional_lifted_vector := by
  ext j
  by_cases hj : j ∈ cover
  · simp [hj, example_7_3_fractional_lifted_vector, lifted_cover_inequality_coeff]
  · rw [lifted_coefficients_apply_of_not_mem hj, example_7_8_weight_eq_six_of_not_mem_cover hj,
      example_7_8_g_six]
    fin_cases j <;> simp [example_7_3_cover_set, example_7_3_fractional_lifted_vector,
      lifted_cover_inequality_coeff] at hj ⊢

/-- The first assertion of Theorem 7.7 applies to g, not to f. -/
theorem example_7_8_sequence_independent_lifting_valid :
    is_valid_inequality knapsack example_7_3_fractional_lifted_vector rhs := by
  rw [← example_7_8_lifted_coefficients_eq]
  exact superadditive_lift_valid weights capacity cover ones rhs example_7_8_g
    example_7_8_base_valid (fun _ h => example_7_8_weight_nonneg_of_mem_cover h)
    (fun _ h => example_7_8_weight_mem_Icc_of_not_mem_cover h) example_7_8_g_super
    (fun _ hz => example_7_8_g_le_profile hz)

theorem example_7_8_sequence_independent_lifting :
    is_lifting_of_base_inequality knapsack cover ones rhs example_7_3_fractional_lifted_vector := by
  refine ⟨example_7_8_sequence_independent_lifting_valid, ?_⟩
  rw [← example_7_8_lifted_coefficients_eq]
  exact fun _ hj => lifted_coefficients_apply_of_mem hj

end Example78
