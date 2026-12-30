/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallCutScan

/-! Uniform separation for the inclusion constraints alone. The cost
includes reading the two systems and writing the full normal and threshold. -/
namespace FlatnessBits.BallCut
open FlatnessSupport Columns
open scoped Matrix
variable {m n : ℕ}
open Polynomial AxisCost AxisProduct
attribute [local irreducible] routine
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

def Valid (v : Option (Plane n)) : Prop :=
  match v with
  | none => directAffineEuclideanBall (D.map (Rat.castHom ℝ)) (fun j => (a j : ℝ)) ⊆
      rational_matrix_polyhedron A b
  | some p =>
      (p.2.2 : ℝ) < score p (D.map (Rat.castHom ℝ)) (fun j => (a j : ℝ)) ∧
      ∀ (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
        directAffineEuclideanBall X x ⊆ rational_matrix_polyhedron A b →
        score p X x ≤ (p.2.2 : ℝ)

theorem valid : Valid A b D a (result A b D a) := by
  cases h : result A b D a with
  | none => exact (safe_iff A b D a).mp ((all_safe A b D a).mp h)
  | some p =>
    obtain ⟨i,hi,rfl⟩ := selected A b D a h
    exact ⟨excluded A b D a i hi,retained A b D a i⟩

theorem empty_iff : write (result A b D a) = [] ↔
    directAffineEuclideanBall (D.map (Rat.castHom ℝ)) (fun j => (a j : ℝ)) ⊆
      rational_matrix_polyhedron A b := by
  rw [← safe_iff,← all_safe]
  cases result A b D a with
  | none => simp [write]
  | some p =>
    have hn : encode p ≠ [] := by
      intro he
      have h := congrArg List.length he
      rw [encode,List.length_append,SystemFrames.frame_length,List.length_nil] at h
      omega
    simp [write,hn]

theorem length : (packet A b D a).length ≤ 11 * AxisInner.size A b D a + 7 := by
  have ha := (size_bounds A b).2
  have hd := shape_length D a
  have hv := vector_size_ge a
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [packet,List.length_append,SystemFrames.frame_length,AxisInner.size,
    rational_linear_system_encoding_size] at *
  omega

theorem measured : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ) (X : Shape d) (x : Fin d → ℚ),
    let out := result U v X x
    Valid U v X x out ∧ ∃ t, Trace routine (packet U v X x) (write out) t ∧
    (packet U v X x).length + t ≤ p.eval (AxisInner.size U v X x) := by
  obtain ⟨p,hp⟩ := routine.polynomial
  refine ⟨(X + p).comp (11 * X + 7),?_⟩
  intro r d U v M x out
  obtain ⟨t,ht,hb⟩ := exact_steps (emitted U v M x)
  refine ⟨valid U v M x,t,ht,?_⟩
  rw [eval_comp]
  have e : (11 * X + 7 : Polynomial ℕ).eval (AxisInner.size U v M x) =
      11 * AxisInner.size U v M x + 7 := by simp
  rw [e]
  apply le_trans _ (evalMono (X + p) (length U v M x))
  rw [eval_add,eval_X,hp]
  exact Nat.add_le_add le_rfl hb

end FlatnessBits.BallCut
