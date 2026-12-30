/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameBody
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordFrameMatrix
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordAffineSystem

/-! The first feasible intersection fixes the origin. The remaining
vertices are chosen by measured comparisons. -/
namespace FlatnessBits.FrameStart
open FrameDet FrameBody Polynomial
open Columns (Shape)
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def pick : Option ((Shape n × Point n) × ℕ) := do
  let (xs,t) ← WordVertices.run A b
  let u ← xs.head?
  let (z,r) ← FramePick.run u xs
  let (B,w) ← WordFrameMatrix.run u z
  return ((B,u),t+r+w)

theorem picked (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ B u t, pick U v = some ((B,u),t) ∧ IsUnit B.det ∧
      Normal (rational_matrix_polyhedron (U * B) (v - U *ᵥ u)) ∧
      t + rational_matrix_encoding_size B + EncodingSize.rationalVector u ≤
        p.eval (VertexBudget.size U v) := by
  obtain ⟨a,ha⟩ := WordVertices.polynomial d
  obtain ⟨q,hq⟩ := PeakSize.polynomial
  obtain ⟨p,hp⟩ := FramePick.selection d
  obtain ⟨f,hf⟩ := WordFrameMatrix.polynomial d
  refine ⟨a + (X^d)^d * p.comp q + f.comp q + q,?_⟩
  intro r U v hi hc
  have hx := VertexList.nonempty U v (hi.mono interior_subset) hc
  let xs := VertexList.points U v
  let u := xs.head hx
  have hu : u ∈ xs := List.head_mem hx
  obtain ⟨z,t,he,hz,ht⟩ := hp xs u hu
  have hh : xs.head? = some u := List.head?_eq_some_head hx
  obtain ⟨hd,hn⟩ := normalize U v u z hi hc hu hz
  refine ⟨matrix u z,u,WordVertices.cost U v + t + WordFrameMatrix.cost u z,?_,hd,hn,?_⟩
  · rw [pick, WordVertices.execution]
    change (xs.head?.bind fun y ↦ _) = _
    rw [hh]
    unfold xs at he
    simp only [Option.bind_some, he, WordFrameMatrix.execution, Option.bind_eq_bind]
    rfl
  · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_comp]
    have hq' := hq U v
    have h₁ := ht.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_left (VertexBudget.cap U v) d) (evalMono p hq'))
    have h₂ := (hf xs u z hu hz.1).trans (evalMono f hq')
    have h₃ := (PeakSize.mem xs u hu).trans hq'
    have h₄ : WordVertices.cost U v ≤ a.eval (VertexBudget.size U v) := ha _ _
    omega

def run : Option ((Shape n × Point n) × (Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)) × ℕ) := do
  let ((B,u),t) ← pick A b
  let (s,r) ← WordAffineSystem.run A b B u
  return ((B,u),s,t+r)

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ B u t, run U v = some ((B,u),(U * B,v - U *ᵥ u),t) ∧ IsUnit B.det ∧
      Normal (rational_matrix_polyhedron (U * B) (v - U *ᵥ u)) ∧
      t + rational_matrix_encoding_size B + EncodingSize.rationalVector u +
        rational_linear_system_encoding_size (U * B) (v - U *ᵥ u) ≤
        p.eval (VertexBudget.size U v) := by
  obtain ⟨p,hp⟩ := picked d
  obtain ⟨q,hq⟩ := WordAffineSystem.polynomial
  refine ⟨p + q.comp (X+p),?_⟩
  intro r U v hi hc
  obtain ⟨B,u,t,he,hd,hn,ht⟩ := hp U v hi hc
  refine ⟨B,u,t+WordAffineSystem.cost U v B u,?_,hd,hn,?_⟩
  · rw [run,he]
    simp only [Option.bind_eq_bind, Option.bind_some, WordAffineSystem.execution]
    rfl
  · simp only [eval_add, eval_comp, eval_X]
    have hq' := (hq U v B u).trans (evalMono q (show _ ≤ VertexBudget.size U v +
        p.eval (VertexBudget.size U v) by unfold VertexBudget.size at *; omega))
    omega

end FlatnessBits.FrameStart
