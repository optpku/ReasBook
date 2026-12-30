/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_9.Extension

/-! Part (ii) on the original real relaxation. No replacement of the
knapsack coefficients, integrality of the data or outside index is used. -/
noncomputable section
namespace Exercise79
open scoped Matrix

variable {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))

def upper (α : ℝ) (j : Fin n) : ℝ := if j ∈ C then 1-α*a j else 0

def lower (α : ℝ) (j : Fin n) : ℝ :=
  α*a j + upper a C α j - cover_indicator (extended_cover_real a C) j

lemma upper_sum (α : ℝ) : ∑ j, upper a C α j = (C.card : ℝ) - α*C.sum a := by
  unfold upper
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

/-- The cover excess lies in (0,a_h], so the strict upper and weak
lower endpoints of the rounding interval both hold, including equality
after deleting h. -/
lemma round_rhs (hc : b < C.sum a ∧ ∀ k ∈ C, (C.erase k).sum a ≤ b)
    (h : Fin n) (hh : h ∈ C) (ha : 0 < a h) :
    ⌊(a h)⁻¹*b + ∑ j, upper a C (a h)⁻¹ j⌋ = (C.card : ℤ)-1 := by
  have hpos : 0 < (a h)⁻¹*(C.sum a-b) := mul_pos (inv_pos.mpr ha) (sub_pos.mpr hc.1)
  have hle : (a h)⁻¹*(C.sum a-b) ≤ 1 := by
    rw [inv_mul_le_iff₀ ha,mul_one,← Finset.sum_erase_add C a hh]
    linarith [hc.2 h hh]
  rw [upper_sum,Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- The explicit multipliers for the capacity row, upper bounds and
lower bounds. A maximum in C suffices, regardless of input ordering. -/
theorem explicit (ha : ∀ i, 0 < a i)
    (hc : b < C.sum a ∧ ∀ k ∈ C, (C.erase k).sum a ≤ b)
    (h : Fin n) (hh : h ∈ C) (hm : ∀ j ∈ C, a j ≤ a h) :
    let α := (a h)⁻¹
    0 ≤ α ∧ (∀ j, 0 ≤ upper a C α j) ∧ (∀ j, 0 ≤ lower a C α j) ∧
    (fun j => α * a j + upper a C α j - lower a C α j) =
      cover_indicator (extended_cover_real a C) ∧
    ⌊α*b + ∑ j, upper a C α j⌋ = (C.card : ℤ)-1 := by
  have hp := ha h
  refine ⟨(inv_pos.mpr hp).le,?_,?_,?_,round_rhs a b C hc h hh hp⟩
  · intro j
    unfold upper
    split
    next hj =>
      rw [sub_nonneg,inv_mul_le_iff₀ hp,mul_one]
      exact hm j hj
    exact le_rfl
  · intro j
    by_cases hj : j ∈ C
    · have he := (mem_extended_cover_real_iff a C j).mpr (Or.inl hj)
      simp [lower,upper,cover_indicator,hj,he]
    by_cases he : j ∈ extended_cover_real a C
    · have hdom := ((mem_extended_cover_real_iff a C j).mp he).resolve_left hj
      simp only [lower,upper,if_neg hj,add_zero,cover_indicator,if_pos he,sub_nonneg]
      rw [le_inv_mul_iff₀ hp,mul_one]
      exact hdom.2 h hh
    · simpa [lower,upper,cover_indicator,hj,he] using
        (mul_nonneg (inv_pos.mpr hp).le (ha j).le)
  · funext j
    simp [lower]

lemma nonempty (hb : 0 ≤ b) (hc : b < C.sum a) : C.Nonempty := by
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hc
  exact hc.not_ge hb

theorem certificate (ha : ∀ i, 0 < a i) (hb : 0 ≤ b)
    (hc : b < C.sum a ∧ ∀ k ∈ C, (C.erase k).sum a ≤ b) :
    ∃ α : ℝ, ∃ u v : Fin n → ℝ, 0 ≤ α ∧ (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧
      (fun j => α * a j + u j - v j) = cover_indicator (extended_cover_real a C) ∧
      ⌊α*b + ∑ j, u j⌋ = (C.card : ℤ)-1 := by
  obtain ⟨h,hh,hm⟩ := C.exists_max_image a (nonempty a b C hb hc.1)
  exact ⟨_,_,_,explicit a b C ha hc h hh hm⟩

end Exercise79
end
