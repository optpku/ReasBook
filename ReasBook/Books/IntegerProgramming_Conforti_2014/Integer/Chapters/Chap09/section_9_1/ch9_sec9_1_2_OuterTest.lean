/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ActiveRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OuterGeometry

/-! A finite rational criterion for the outer inclusion of a compact polyhedron. -/
namespace FlatnessBits.VertexTest
open FlatnessGeometry Columns
variable {n m : ℕ}

theorem check_iff (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Shape n) (a : Fin n → ℚ) (hk : IsCompact (rational_matrix_polyhedron A b)) :
    check A b C a = true ↔ rational_matrix_polyhedron A b ⊆ E C a := by
  rw [check_iff_rows]
  constructor
  · intro h
    apply OuterGeometry.subset A b C a hk
    intro x hx
    obtain ⟨r,hu,he⟩ := ActiveRows.select A b hx
    have htest := h r hu
    rw [recover A b r hu he] at htest
    exact htest hx.1
  · exact fun h _ _ hx ↦ h hx

end FlatnessBits.VertexTest
