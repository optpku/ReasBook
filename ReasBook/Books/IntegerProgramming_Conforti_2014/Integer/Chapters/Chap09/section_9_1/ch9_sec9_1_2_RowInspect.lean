/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowClear

namespace FlatnessBits.RowInspect
open Binary BitRoutine Polynomial
variable {m n : ℕ}

def routine (n : ℕ) := RowLabels.classify (n+1) (EndMachine.routine (n+1))
  ((RowClear.routine (n+1)).seq (DescentPacket.wrap false))

theorem inspection (n : ℕ) : StageControl.Inspects n (routine n) :=
  RowDecision.inspection n (RowClear.clears _)

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ c t, IndexedCode.compute (routine n) (system A b) =
      some (DescentControl.label A c,t) ∧ RowClassification.correct A b c ∧
      (DescentControl.label A c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := (routine n).textbook (n+1)
  obtain ⟨_,hi⟩ := RowClassification.detailed n
  refine ⟨p,?_⟩
  intro m A b hc
  obtain ⟨c,u,he,_,hv⟩ := hi A b
  obtain ⟨t,ht,hl,hb⟩ := hp A b _ (inspection n A b hc c u he)
  exact ⟨c,t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],hv,hl,hb⟩

theorem search (n : ℕ)
    (hp : ∀ i < n, ∃ g, StageSelect.Projects i g)
    (hf : ∀ i < n, FixedDimensionFlatness (i+1)) :
    LenstraSearch n ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
        ChildAnswers.Correct A b y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size A b) :=
  RowDecision.search n (fun i _ => ⟨_,RowClear.clears _⟩) hp hf

end FlatnessBits.RowInspect
