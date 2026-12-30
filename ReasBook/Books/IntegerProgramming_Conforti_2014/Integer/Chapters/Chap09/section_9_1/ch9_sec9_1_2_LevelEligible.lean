/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelDivides

namespace FlatnessBits.LevelEligible
open Binary BitRoutine FieldOps RowProduct Polynomial BranchSearch
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
  (d : Fin (n+1) → ℤ)

def routine (n : ℕ) :=
  (OperandBundle.fork (peek.seq (LevelGcd.routine (n+1)))
    ((LevelProject.routine n).seq mark)).seq LevelDivides.keep

def levels := (LevelProject.levels A b d).filter (fun j => decide (coefficientGcd d ∣ j))

theorem same {l r : ℚ} (he : Projection.extrema A b d = some (l,r)) :
    levels A b d = LayerSlices.allowed (makeCut d l r) (makeCut d l r).levels := by
  rw [levels,LevelProject.levels,he]
  rfl

theorem emits (hc : IsCompact (rational_matrix_polyhedron A b))
    (hd : DescentControl.Eligible A b d) :
    (routine n).Emits (DirectionBits.input A b d) (LevelWindow.output (levels A b d)) := by
  have hg := chain (peeked (vector d) (system A b)) (LevelGcd.emits d)
  have hj := chain (LevelProject.emits A b d hc hd) (packed integer (LevelProject.levels A b d))
  exact chain (OperandBundle.paired hg hj) (LevelDivides.kept _ _)

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n+1)) ℚ) (v : Fin m → ℚ) (c : Fin (n+1) → ℤ),
    IsCompact (rational_matrix_polyhedron U v) → DescentControl.Eligible U v c →
    ∃ t, IndexedCode.compute (routine n) (DirectionBits.input U v c) =
      some (LevelWindow.output (levels U v c),t) ∧
      (LevelWindow.output (levels U v c)).length < t ∧
      t ≤ p.eval (ProjectionPolynomial.size U v c) := by
  obtain ⟨p,hp⟩ := (routine n).polynomial
  refine ⟨p.comp (5*X+C (2*(n+1).size+3)),?_⟩
  intro m U v c hc hd
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (emits U v c hc hd)
  refine ⟨t,ht,hl,hb.trans ?_⟩
  rw [← hp,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  apply evalMono
  rw [DirectionBits.input,List.length_append,SignedSum.frame_size,DirectionBits.length,
    ProjectionPolynomial.size]
  have := (size_bounds U v).2
  omega

end FlatnessBits.LevelEligible
