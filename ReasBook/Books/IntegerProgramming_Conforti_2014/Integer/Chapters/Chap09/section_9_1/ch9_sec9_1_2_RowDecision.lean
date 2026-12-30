/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndMachine

namespace FlatnessBits.RowDecision
open Binary BitRoutine Polynomial

def feasible (n : ℕ) := RowSingleton.check n (EndMachine.routine n)

theorem decision (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    ∃ y t, IndexedCode.compute (feasible n) (system A b) = some ([y],t) ∧
      (y = true ↔ (rational_matrix_polyhedron A b).Nonempty) ∧
      1 < t ∧ t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := (feasible n).textbook n
  refine ⟨p,?_⟩
  intro m A b
  obtain ⟨t,he,hl,ht⟩ := hp A b _ (RowSingleton.checked (EndMachine.tests n) A b)
  refine ⟨_,t,by rw [IndexedCode.compute,IndexedCode.exact_run,he],?_,hl,ht⟩
  rcases ZeroImage.zero_cases A b with ⟨h,hz⟩ | ⟨h,hz⟩
  · rw [h,hz]
    simp [SingletonEnds.same]
  · rw [h]
    exact iff_of_true rfl hz

/-- In the fixed case return the addressed rational row, without converting
it to a primitive or denominator-cleared direction. -/
def classify (n : ℕ) :=
  RowLabels.classify (n+1) (EndMachine.routine (n+1)) (DescentPacket.wrap false)

theorem classified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ c t, IndexedCode.compute (classify n) (system A b) =
      some (RowLabels.label A (fun v => frame (rationals v)) c,t) ∧
      RowClassification.correct A b c ∧
      (RowLabels.label A (fun v => frame (rationals v)) c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := (classify n).textbook (n+1)
  obtain ⟨_,hi⟩ := RowClassification.detailed n
  refine ⟨p,?_⟩
  intro m A b hc
  obtain ⟨c,u,he,_,hv⟩ := hi A b
  have h := RowLabels.physical (EndMachine.tests (n+1)) (fun v => frame (rationals v))
    (fun v _ => DescentPacket.framed _) A b hc c u he
  obtain ⟨t,ht,hl,hb⟩ := hp A b _ h
  exact ⟨c,t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],hv,hl,hb⟩

theorem inspection (n : ℕ) {d : BitRoutine} (hd : RowLabels.Clears (n+1) d) :
    StageControl.Inspects n (RowLabels.classify (n+1) (EndMachine.routine (n+1))
      (d.seq (DescentPacket.wrap false))) :=
  RowLabels.inspected (EndMachine.tests _) hd

theorem search (n : ℕ)
    (hd : ∀ i < n, ∃ d, RowLabels.Clears (i+1) d)
    (hp : ∀ i < n, ∃ g, StageSelect.Projects i g)
    (hf : ∀ i < n, FixedDimensionFlatness (i+1)) :
    LenstraSearch n ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
        ChildAnswers.Correct A b y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  apply StageReduction.search n _ hp hf
  intro i hi
  obtain ⟨d,h⟩ := hd i hi
  exact ⟨_,inspection i h⟩

end FlatnessBits.RowDecision
