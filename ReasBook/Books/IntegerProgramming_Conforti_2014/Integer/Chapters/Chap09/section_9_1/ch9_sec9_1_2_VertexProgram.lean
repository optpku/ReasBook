/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexSelect
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameBody

namespace FlatnessBits.VertexProgram
open Binary BitRoutine RowProduct Polynomial VertexRows VertexFields
open VertexTest (tuples candidate)
open VertexList (valid points)
variable {m n : ℕ}

def routine (n : ℕ) := (listing n).seq (RecordBroadcast.each (VertexSelect.routine n))

def output (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) := items point (points A b)

theorem filter {α : Type} (f : α → Bool) (g : α → Bits) (xs : List α) :
    (xs.filter f).flatMap g = xs.flatMap (fun i => if f i then g i else []) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : f i <;> simp [h,ih]

theorem emitted (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (routine n).Emits (system A b) (output A b) := by
  rw [output,items,points,List.flatMap_map,filter]
  exact chain (listed A b) (RecordBroadcast.traverse (input (system A b))
    (fun r => if valid A b r then frame (point (candidate A b r)) else [])
    (tuples m n) (VertexSelect.selected_entry A b))

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    ∃ t, IndexedCode.compute (routine n) (system A b) = some (output A b,t) ∧
      (output A b).length < t ∧ t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := (routine n).textbook n
  refine ⟨p,?_⟩
  intro m A b
  obtain ⟨t,ht,hl,hb⟩ := hp A b _ (emitted A b)
  exact ⟨t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],hl,hb⟩

end FlatnessBits.VertexProgram
