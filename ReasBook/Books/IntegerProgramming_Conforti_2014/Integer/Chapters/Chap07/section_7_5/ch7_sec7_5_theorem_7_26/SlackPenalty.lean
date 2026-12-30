/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SlackProgram

/-! Penalize positive slack at a scale fixed by vertex and objective
lengths. The proof works for any returned maximizer, including ties. -/
namespace EllipsoidCut.Grid.Slack
open EncodingSize FixedQuery
open Homogeneous
open scoped Matrix
variable {n m : ℕ}

def valueWidth (C H : ℕ) := 2*(C+H)+3
def exponent (C H : ℕ) := H+valueWidth C H+2
def costVector (c : Vec n) (H : ℕ) : Vec (n+1) :=
  Fin.cons (-(2^exponent (rationalVector c) H)) c

lemma score (c : Vec n) (H : ℕ) (u : V (n+1)) :
    realVec (costVector c H) ⬝ᵥ u =
    -(2:ℝ)^exponent (rationalVector c) H*u 0+realVec c ⬝ᵥ rest u := by
  simp [costVector,realVec,dotProduct,rest,Fin.sum_univ_succ]

lemma zero_mem (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : V n) :
    (Fin.cons 0 x : V (n+1)) ∈ body A b ↔ x ∈ rational_matrix_polyhedron A b := by
  rw [mem,mem_rational_matrix_polyhedron]
  simp only [Fin.cons_zero,le_refl,zero_le_one,true_and,add_zero,
    show rest (Fin.cons 0 x : V (n+1)) = x by funext; simp [rest]]
  rfl

lemma strong_penalty (C H : ℕ) {t : ℚ} (ht : rational t ≤ H) (hp : 0 < (t:ℝ)) :
    4*(2:ℝ)^valueWidth C H ≤ (2:ℝ)^exponent C H * t := by
  have hc := positive_gap ht (by exact_mod_cast hp)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (show 0 ≤ (2:ℝ)^exponent C H by positivity))
  rw [exponent,pow_add,pow_add]
  field_simp
  norm_num

theorem penalty {k H : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    {v : Fin k → Vec (n+1)} (e : body A b = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ H) (c : Vec n) {y : Vec (n+1)}
    (hy : Optimizes (body A b) (costVector c H) (.vertex y)) :
    y 0 = 0 ∧ Optimizes (rational_matrix_polyhedron A b) c (.vertex (tail y)) := by
  let J := valueWidth (rationalVector c) H
  let a := realVec (costVector c H)
  let z := realVec y
  have hm (i) : realVec (v i) ∈ body A b := by
    rw [e]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  have hv (i) : |realVec c ⬝ᵥ rest (realVec (v i))| ≤ (2:ℝ)^J := by
    change |realVec c ⬝ᵥ realVec (tail (v i))| ≤ _
    rw [← cast_dot]
    exact abs_le_pow ((dot_bits _ _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((tail_bits _).trans (hw i)) _)) _))
  have lower : -(2:ℝ)^J ≤ a ⬝ᵥ z := by
    obtain ⟨x,hx⟩ := hne
    have hx' := (zero_mem A b x).mpr hx
    apply le_trans _ (hy.2 _ hx')
    rw [score,Fin.cons_zero,mul_zero,zero_add]
    change (Fin.cons 0 x : V (n+1)) ∈ {u | -(2:ℝ)^J ≤ realVec c ⬝ᵥ rest u}
    rw [e] at hx'
    refine convexHull_min ?_ ?_ hx'
    · rintro _ ⟨i,rfl⟩
      exact (abs_le.mp (hv i)).1
    · intro x hx y hy r s hr hs hrs
      change -(2:ℝ)^J ≤ realVec c ⬝ᵥ (r • rest x+s • rest y)
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      exact (show -(2:ℝ)^J = r*(-(2:ℝ)^J)+s*(-(2:ℝ)^J) by rw [← add_mul,hrs,one_mul]).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs))
  have tight : a ⬝ᵥ z + z 0 ≤ a ⬝ᵥ z := by
    have hy' := hy.1
    rw [e] at hy'
    change z ∈ {u : V (n+1) | a ⬝ᵥ u+u 0 ≤ a ⬝ᵥ z}
    refine convexHull_min ?_ ?_ hy'
    · rintro _ ⟨i,rfl⟩
      change a ⬝ᵥ realVec (v i)+realVec (v i) 0 ≤ a ⬝ᵥ z
      have hh := (mem A b _).mp (hm i)
      rcases hh.1.eq_or_lt with ht|ht
      · rw [← ht,add_zero]
        exact hy.2 _ (hm i)
      · have hb := strong_penalty (rationalVector c) H ((coord_bits _ 0).trans (hw i)) ht
        apply le_trans _ lower
        unfold a
        rw [score]
        change 4*(2:ℝ)^J ≤ _ * realVec (v i) 0 at hb
        linarith only [hb,hh.2.1,(abs_le.mp (hv i)).2,
          show 1 ≤ (2:ℝ)^J from one_le_pow₀ (by norm_num)]
    · intro x hx y hy r s hr hs hrs
      simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul] at hx hy ⊢
      linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
        congrArg (fun t : ℝ => t*(a ⬝ᵥ z)) hrs]
  have hm' := (mem A b _).mp hy.1
  have hz : realVec y 0 = 0 := le_antisymm (by change z 0 ≤ 0; linarith only [tight]) hm'.1
  refine ⟨by exact_mod_cast (show (y 0:ℝ) = 0 from hz),?_,fun x hx => ?_⟩
  · apply (mem_rational_matrix_polyhedron _ _ _).mpr
    intro i
    have h := hm'.2.2 i
    rw [hz,add_zero] at h
    exact h
  · have h := hy.2 _ ((zero_mem A b x).mpr hx)
    rw [score,score,hz,Fin.cons_zero,mul_zero,zero_add,zero_add,
      show rest (Fin.cons 0 x : V (n+1)) = x by funext; simp [rest]] at h
    exact h

end EllipsoidCut.Grid.Slack
