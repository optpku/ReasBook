/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordProjection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial

/-! One polynomial per fixed dimension for the arithmetic of projecting
an arbitrary rational linear system. The terminal allowance also covers
scanning signs or extracting both endpoints of the resulting interval. -/
namespace FlatnessBits.ProjectionPolynomial
open Polynomial WordProjection
open WordPolynomial (limit limit_eval)

noncomputable def envelope : ℕ → Polynomial ℕ → Polynomial ℕ → Polynomial ℕ
  | 0,r,k => r * (10 * limit (10*k+20))
  | n + 1,r,k =>
    r * (2 * limit (k+8)) + C (n + 2) * ((r*r+r) * limit (4*k+14)) +
      envelope n (r*r+r) (8*(k+1)+1)

def terminal (s : Projection.System 1) (k : ℕ) :=
  s.m * (10 * FractionCost.limit (10*k+20))

theorem bound {n : ℕ} (s : Projection.System (n + 1)) (x : ℕ) (r k : Polynomial ℕ)
    (hr : s.m ≤ r.eval x) (hk : Projection.Fits s (k.eval x)) :
    ∃ w, Projection.Fits (Projection.first s) w ∧
      cost s + terminal (Projection.first s) w ≤ (envelope n r k).eval x := by
  induction n generalizing r k with
  | zero =>
    refine ⟨k.eval x,hk,?_⟩
    simp only [cost,Projection.first,terminal,envelope,eval_mul,limit_eval,eval_add,
      eval_ofNat,zero_add]
    exact Nat.mul_le_mul_right _ hr
  | succ n ih =>
    have h := (Projection.row_count s.A).trans (Nat.add_le_add (Nat.mul_le_mul hr hr) hr)
    obtain ⟨w,hw,ht⟩ := ih (Projection.step s.A s.b) (r*r+r) (8*(k+1)+1)
      (by simpa only [eval_add,eval_mul] using h)
      (by simpa only [eval_add,eval_mul,eval_ofNat,eval_one] using ProjectionEntry.next s _ hk)
    refine ⟨w,hw,?_⟩
    rw [cost,Projection.first,add_assoc,envelope,eval_add]
    refine Nat.add_le_add ?_ ht
    simp only [eval_mul,eval_add,limit_eval,eval_C,eval_ofNat]
    exact step_bound s _ _ hr hk

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def size := rational_linear_system_encoding_size A b + EncodingSize.integerVector d

noncomputable def poly (n : ℕ) := envelope n (X+2) (X+3)

theorem graph_bound :
    ∃ w, Projection.Fits (Projection.project A b d) w ∧
      cost (graph A b d) + terminal (Projection.project A b d) w ≤ (poly n).eval (size A b d) := by
  apply bound (graph A b d) (size A b d) (X+2) (X+3)
  · simp only [graph,eval_add,eval_X,eval_ofNat,size,rational_linear_system_encoding_size]
    have := vector_size_ge b
    omega
  · simp only [eval_add,eval_X,eval_ofNat]
    exact Projection.graph_fits A b d

theorem certified :
    ∃ t, project A b d = some (Projection.project A b d,t) ∧
      t ≤ (poly n).eval (size A b d) := by
  obtain ⟨w,_,h⟩ := graph_bound A b d
  exact ⟨_,project_spec A b d,(Nat.le_add_right _ _).trans h⟩

end FlatnessBits.ProjectionPolynomial
