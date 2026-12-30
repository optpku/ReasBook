/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowLocate

namespace FlatnessBits.RowSingleton
open Binary GraphJoin FieldBranch BitRoutine
open MatrixCommit (copyBits copy_spec)
open RowAccess (indexed)
variable {m n : ℕ} {q : BitRoutine}

def value (s : Projection.System (n + 1)) :=
  let u := Projection.first s
  SingletonEnds.same (Endpoints.bounds u.A u.b)

def Tests (n : ℕ) (q : BitRoutine) :=
  ∀ s : Projection.System (n + 1), q.Emits (system s.A s.b) [value s]

def row (d : ℕ) (q : BitRoutine) :=
  (together (nonzero d) copyBits).seq
    (branch (tag false erase) ((GraphBits.routine d).seq q))

theorem marked (hq : Tests n q) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (i : Fin m) :
    (row n q).Emits (indexed i.val (system A b)) [WordRows.flag A b i] := by
  have h := concat (nz_spec A b i) (copy_spec _)
  have he : WordRows.flag A b i = (decide (A i ≠ 0) && value (RowGraph.graph A b i)) := by
    change WordFixed.flag (A i) (RowGraph.extrema A b i) =
      (decide (A i ≠ 0) && SingletonEnds.same (RowGraph.extrema A b i))
    cases RowGraph.extrema A b i with
    | none => simp [WordFixed.flag,SingletonEnds.same]
    | some z => cases z; rfl
  rw [he]
  cases e : decide (A i ≠ 0) with
  | false =>
    rw [e] at h
    exact chain h (selected _ _ false (tagged false (a := erase) ⟨1,rfl⟩))
  | true =>
    rw [e] at h
    exact chain h (selected _ _ true (chain (GraphBits.emits A b i) (hq (RowGraph.graph A b i))))

def check (n : ℕ) (q : BitRoutine) :=
  (ObjectiveGraph.routine (n := n) none).seq q

theorem checked (hq : Tests n q) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (check n q).Emits (system A b) [SingletonEnds.same (Projection.extrema A b 0)] :=
  chain (ObjectiveGraph.emits A b none) (hq ⟨m+2,Graph.mat A (0 : Fin n → ℤ),Graph.rhs b⟩)

theorem empty (hq : Tests n q) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h : rational_matrix_polyhedron A b = ∅) :
    (check n q).Emits (system A b) [false] := by
  have he := checked hq A b
  rw [(ZeroImage.zero_none A b).mpr h] at he
  exact he

theorem nonempty (hq : Tests n q) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h : (rational_matrix_polyhedron A b).Nonempty) :
    (check n q).Emits (system A b) [true] := by
  have he := checked hq A b
  rw [(ZeroImage.zero_pair A b).mpr h] at he
  exact he

end FlatnessBits.RowSingleton
