/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelWindow

namespace FlatnessBits.LevelProject
open Binary BitRoutine FieldBranch GraphJoin Polynomial
open MatrixCommit (copyBits copy_spec)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
  (d : Fin (n+1) → ℤ)

def cap (n : ℕ) := LayerLimit.branches (n+1)+1
def levels := match Projection.extrema A b d with
  | none => []
  | some (l,r) => Levels.levels l r

def routine (n : ℕ) :=
  (together (FieldOps.drop.seq (RowDecision.feasible (n+1))) copyBits).seq
    (branch erase ((EndRange.routine (n+1)).seq (LevelWindow.routine (cap n))))

theorem emits (hc : IsCompact (rational_matrix_polyhedron A b))
    (hd : DescentControl.Eligible A b d) :
    (routine n).Emits (DirectionBits.input A b d) (LevelWindow.output (levels A b d)) := by
  have h := Projection.extrema_spec A b d hc
  have get := FieldOps.dropped (vector d) (system A b)
  unfold levels
  cases he : Projection.extrema A b d with
  | none =>
    rw [he] at h
    have hh := RowSingleton.empty (EndMachine.tests _) A b h
    exact chain (concat (chain get hh) (copy_spec _)) (selected _ _ false (show erase.Emits (DirectionBits.input A b d) [] from ⟨1,rfl⟩))
  | some lr =>
    obtain ⟨l,r⟩ := lr
    rw [he] at h
    obtain ⟨x,hx,_⟩ := h.1.1
    have hh := RowSingleton.nonempty (EndMachine.tests _) A b ⟨x,hx⟩
    have hk : (Levels.levels l r).length ≤ cap n :=
      (DescentVolume.count A b hc d hd he).trans (Nat.add_le_add_right (LayerLimit.majorant _) 1)
    exact chain (concat (chain get hh) (copy_spec _))
      (selected _ _ true (chain (EndRange.emitted A b d he) (LevelWindow.listing l r _ hk)))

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

end FlatnessBits.LevelProject
