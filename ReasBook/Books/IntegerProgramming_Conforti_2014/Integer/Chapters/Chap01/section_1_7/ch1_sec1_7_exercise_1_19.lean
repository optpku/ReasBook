/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

/-! Exercise 1.19. Count the cells entered across a vertical or a horizontal
grid line. At a lattice point both descriptions give the same cell. -/
namespace Checkerboard
open Finset

/-- The segment t ↦ (tm,tn) meets the open interior of the cell (i,j). -/
def Traversed (m n i j : ℕ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ i < t*m ∧ t*m < (i:ℝ)+1 ∧ j < t*n ∧ t*n < (j:ℝ)+1

noncomputable def cells (m n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (range m ×ˢ range n).filter fun p => Traversed m n p.1 p.2

def vertical (m n : ℕ) := (range m).image fun i => (i, i*n/m)
def horizontal (m n : ℕ) := (range n).image fun j => (j*m/n, j)

variable {m n i j : ℕ}

lemma mem_vertical : (i,j) ∈ vertical m n ↔ i < m ∧ i*n/m = j := by
  simp [vertical]

lemma mem_horizontal : (i,j) ∈ horizontal m n ↔ j < n ∧ j*m/n = i := by
  simp [horizontal, and_assoc, and_comm]

lemma geometry (hm : 0 < m) (hn : 0 < n) (hi : i < m) (hj : j < n) :
    Traversed m n i j ↔ i*n < (j+1)*m ∧ j*m < (i+1)*n := by
  have hm' : (0:ℝ) < m := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have e : Traversed m n i j ↔
      (i:ℝ)/m < (j+1:ℝ)/n ∧ (j:ℝ)/n < (i+1:ℝ)/m := by
    constructor
    · rintro ⟨t, _, _, h₁, h₂, h₃, h₄⟩
      exact ⟨lt_trans ((div_lt_iff₀ hm').mpr h₁) ((lt_div_iff₀ hn').mpr h₄),
        lt_trans ((div_lt_iff₀ hn').mpr h₃) ((lt_div_iff₀ hm').mpr h₂)⟩
    · rintro ⟨a,b⟩
      have hlt : max ((i:ℝ)/m) (j/n) < min ((i+1:ℝ)/m) ((j+1:ℝ)/n) :=
        max_lt (lt_min (div_lt_div_of_pos_right (by linarith) hm') a)
          (lt_min b (div_lt_div_of_pos_right (by linarith) hn'))
      obtain ⟨t, hl, hu⟩ := exists_between hlt
      obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hl
      obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hu
      exact ⟨t, le_trans (by positivity) hl₁.le,
        hu₁.le.trans ((div_le_iff₀ hm').mpr (by simpa using hi')),
        (div_lt_iff₀ hm').mp hl₁, (lt_div_iff₀ hm').mp hu₁,
        (div_lt_iff₀ hn').mp hl₂, (lt_div_iff₀ hn').mp hu₂⟩
  rw [e, div_lt_div_iff₀ hm' hn', div_lt_div_iff₀ hn' hm']
  norm_cast

lemma union_eq (hm : 0 < m) (hn : 0 < n) :
    cells m n = vertical m n ∪ horizontal m n := by
  classical
  ext ⟨i,j⟩
  simp only [cells, mem_filter, mem_product, mem_range, mem_union, mem_vertical, mem_horizontal]
  constructor
  · rintro ⟨⟨hi,hj⟩,he⟩
    obtain ⟨a,b⟩ := (geometry hm hn hi hj).mp he
    rcases le_total (j*m) (i*n) with h|h
    · exact Or.inl ⟨hi, Nat.div_eq_of_lt_le h a⟩
    · exact Or.inr ⟨hj, Nat.div_eq_of_lt_le h b⟩
  · rintro (⟨hi,rfl⟩|⟨hj,rfl⟩)
    · have hj := (Nat.div_lt_iff_lt_mul hm).mpr
        (show i*n < n*m by rw [Nat.mul_comm n]; exact (Nat.mul_lt_mul_right hn).mpr hi)
      refine ⟨⟨hi,hj⟩, (geometry hm hn hi hj).mpr ⟨?_, ?_⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
      · exact lt_of_le_of_lt ((Nat.le_div_iff_mul_le hm).mp le_rfl)
          ((Nat.mul_lt_mul_right hn).mpr (Nat.lt_succ_self _))
    · have hi := (Nat.div_lt_iff_lt_mul hn).mpr
        (show j*m < m*n by rw [Nat.mul_comm m]; exact (Nat.mul_lt_mul_right hm).mpr hj)
      refine ⟨⟨hi,hj⟩, (geometry hm hn hi hj).mpr ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_lt ((Nat.le_div_iff_mul_le hn).mp le_rfl)
          ((Nat.mul_lt_mul_right hm).mpr (Nat.lt_succ_self _))
      · exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)

lemma corner (hm : 0 < m) (hn : 0 < n) :
    (i,j) ∈ vertical m n ∩ horizontal m n ↔ i < m ∧ j < n ∧ i*n = j*m := by
  rw [mem_inter, mem_vertical, mem_horizontal]
  constructor
  · rintro ⟨⟨hi,a⟩,hj,b⟩
    exact ⟨hi,hj, le_antisymm ((Nat.le_div_iff_mul_le hn).mp b.ge)
      ((Nat.le_div_iff_mul_le hm).mp a.ge)⟩
  · rintro ⟨hi,hj,e⟩
    exact ⟨⟨hi, by rw [e, Nat.mul_div_cancel _ hm]⟩, hj, by rw [← e, Nat.mul_div_cancel _ hn]⟩

lemma overlap (hm : 0 < m) (hn : 0 < n) :
    (vertical m n ∩ horizontal m n).card = m.gcd n := by
  let g := m.gcd n
  let a := m/g
  let b := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hm' : a*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hn' : b*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hg
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hs : vertical m n ∩ horizontal m n = (range g).image (fun k => (a*k,b*k)) := by
    ext ⟨i,j⟩
    rw [corner hm hn, mem_image]
    constructor
    · rintro ⟨hi,_,he⟩
      have hab : i*b = j*a := Nat.mul_right_cancel hg
        (by rw [mul_assoc, mul_assoc, hm', hn']; exact he)
      obtain ⟨k,rfl⟩ := hcop.dvd_of_dvd_mul_right (show a ∣ i*b by rw [hab]; exact dvd_mul_left _ _)
      have hj : b*k = j := Nat.mul_left_cancel ha (by linarith)
      exact ⟨k, mem_range.mpr ((Nat.mul_lt_mul_left ha).mp (by rwa [hm'])), by rw [hj]⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hk' := mem_range.mp hk
      refine ⟨?_, ?_, ?_⟩
      · exact ((Nat.mul_lt_mul_left ha).mpr hk').trans_eq hm'
      · exact ((Nat.mul_lt_mul_left hb).mpr hk').trans_eq hn'
      · calc
          a*k*n = a*k*(b*g) := by rw [hn']
          _ = b*k*(a*g) := by ring
          _ = b*k*m := by rw [hm']
  rw [hs, card_image_of_injective, card_range]
  exact fun _ _ e => Nat.mul_left_cancel ha (Prod.mk.inj e).1

theorem exercise_1_19 (hm : 0 < m) (hn : 0 < n) :
    (cells m n).card = m+n-m.gcd n := by
  have hv : (vertical m n).card = m := by
    rw [vertical, card_image_of_injective, card_range]
    exact fun _ _ e => (Prod.mk.inj e).1
  have hh : (horizontal m n).card = n := by
    rw [horizontal, card_image_of_injective, card_range]
    exact fun _ _ e => (Prod.mk.inj e).2
  have e := card_union_add_card_inter (vertical m n) (horizontal m n)
  rw [← union_eq hm hn, hv, hh, overlap hm hn] at e
  omega

end Checkerboard
