/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SimplexScore

namespace FlatnessBits.SimplexPick
open Binary BitRoutine FieldOps FrameDet RowProduct
open VertexFields (point)
open SimplexScore (data score)
open RationalGrid (vectors vectors_mem)
open OperandBundle (fork paired)
attribute [local irreducible] VertexTuples.routine SimplexScore.routine ScoreSelect.body
variable {n : ℕ}

def list (n : ℕ) :=
  (fork peek ((VertexTuples.routine n).seq mark)).seq JobProgram.machine

def routine (n : ℕ) :=
  (list n).seq ((RowLoop.machine (ScoreSelect.body (SimplexScore.routine n))).seq peek)

theorem listed (u : Point n) (xs : List (Point n)) :
    (list n).Emits (items point (u::xs)) (items (data u) (vectors (u::xs) n)) := by
  have he : peek.Emits (items point (u::xs)) (point u) := peeked _ _
  exact chain (paired he (chain (VertexTuples.vectors point (u::xs) n) (packed _ _)))
    (copies _ _ _)

theorem maximal (u : Point n) (xs : List (Point n)) :
    ∃ z, FramePick.Maximal u (u::xs) z ∧
      (routine n).Emits (items point (u::xs)) (data u z) := by
  have hn : vectors (u::xs) n ≠ [] := by
    apply List.ne_nil_of_mem (a := fun _ => u)
    exact (vectors_mem _ _).mpr fun _ => List.mem_cons_self
  obtain ⟨z,hz,ht,h⟩ := ScoreFold.output (data u) (score u) (SimplexScore.emitted u)
    (vectors (u::xs) n) hn
  refine ⟨z,⟨(vectors_mem _ _).mp hz,?_⟩,?_⟩
  · intro w hw
    exact sq_le_sq.mp (ht w ((vectors_mem _ _).mpr hw))
  · have he := peeked (data u z) []
    rw [List.append_nil] at he
    exact chain (listed u xs) (chain h he)

def select (n : ℕ) := (VertexProgram.routine n).seq (routine n)

theorem selected {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ u ∈ VertexList.points A b, ∃ z, FramePick.Maximal u (VertexList.points A b) z ∧
      (select n).Emits (system A b) (data u z) := by
  have he := VertexProgram.emitted A b
  unfold VertexProgram.output at he
  have hn := VertexList.nonempty A b (hi.mono interior_subset) hc
  cases h : VertexList.points A b with
  | nil => contradiction
  | cons u xs =>
    rw [h] at he
    obtain ⟨z,hz,hs⟩ := maximal u xs
    exact ⟨u,List.mem_cons_self,z,hz,chain he hs⟩

end FlatnessBits.SimplexPick
