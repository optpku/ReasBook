/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordCoordinates
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerImage

/-! Compose coordinate rounding with reconstruction, charging the two
executed arithmetic stages at their respective input lengths. -/
namespace FlatnessBits.WordRoundPoint
open Columns RestoreSize EncodingSize Polynomial
variable {n : ℕ} (a : Fin n → ℚ) (U V : ZMatrix n)

def run : Option ((Fin n → ℤ) × ℕ) := do
  let (z,t) ← WordCoordinates.run a U
  let (x,u) ← IntegerImage.run V z
  return (x,t+u)

noncomputable def middle : Polynomial ℕ := X*(3 + 2*X) + 2*X
noncomputable def output : Polynomial ℕ := X*(X+X+middle)

theorem lengths {s : ℕ} (ha : rationalVector a ≤ s) (hu : matrixSize U ≤ s)
    (hv : matrixSize V ≤ s) :
    AnswerSize.coordinateBound a U ≤ middle.eval s ∧
    AnswerSize.pointBound a U V ≤ output.eval s := by
  have hn := (vector_size_ge a).trans ha
  have h : AnswerSize.coordinateBound a U ≤ middle.eval s := by
    simp only [AnswerSize.coordinateBound,middle,eval_mul,eval_add,eval_X,eval_ofNat]
    gcongr
  refine ⟨h, ?_⟩
  simp only [AnswerSize.pointBound,output,eval_mul,eval_add,eval_X]
  gcongr

theorem certified : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (b : Fin k → ℚ) (M N : ZMatrix k),
    ∃ t, run b M N = some (RoundPoint.point b M N,t) ∧
      t ≤ p.eval (WordCoordinates.size b M + matrixSize N) := by
  obtain ⟨p,hp⟩ := WordCoordinates.certified
  obtain ⟨q,hq⟩ := IntegerImage.certified
  refine ⟨p + q.comp (X+middle), ?_⟩
  intro k b M N
  let s := WordCoordinates.size b M + matrixSize N
  have hb : rationalVector b ≤ s := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hm : matrixSize M ≤ s := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hn : matrixSize N ≤ s := Nat.le_add_left _ _
  obtain ⟨t,ht,ht'⟩ := hp b M
  obtain ⟨u,hu,hu'⟩ := hq N (AnswerSize.coordinates b M)
  refine ⟨t+u, ?_, ?_⟩
  · simp only [run,ht,Option.bind_eq_bind,Option.bind_some,hu]
    rfl
  · rw [eval_add,eval_comp,eval_add,eval_X]
    exact Nat.add_le_add (ht'.trans (evalMono p (Nat.le_add_right _ _)))
      (hu'.trans (evalMono q (Nat.add_le_add hn
        ((AnswerSize.coordinates_size b M).trans (lengths b M N hb hm hn).1))))

end FlatnessBits.WordRoundPoint
