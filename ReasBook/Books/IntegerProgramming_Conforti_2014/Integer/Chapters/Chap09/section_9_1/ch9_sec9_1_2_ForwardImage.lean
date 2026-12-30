/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardConvert
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpRange
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Adapters

namespace FlatnessBits.Forward.Elim
open FlatnessGeometry WitnessDecode Columns
attribute [local irreducible] convertShape

theorem converter : ∃ p : Solver, ∀ {d : ℕ} (M : Shape d) (a : Fin d → ℚ),
    IsUnit M.det → p.Produces (system M a) (system M⁻¹ a) := by
  obtain ⟨f,hf⟩ := convertShape.polynomial
  exact ⟨⟨convertShape.code,f⟩,fun M a hm => BitRoutine.to_solver f hf (convert_ok M a hm)⟩

theorem transport : ∃ p : Solver, ∀ s : Solver, ∀ d,
    (EllipsoidCorrect s d → ImageCorrect (ProgramChain.compose p s) d) ∧
    (ImageCorrect s d → EllipsoidCorrect (ProgramChain.compose p s) d) := by
  obtain ⟨p,hp⟩ := converter
  refine ⟨p,?_⟩
  intro s d
  constructor
  · intro h M a hm
    rw [image_eq_E_inv hm]
    obtain ⟨c,hc⟩ := h M⁻¹ a (Matrix.isUnit_nonsing_inv_det M hm)
    exact ⟨c,ProgramChain.produces (hp M a hm) hc⟩
  · intro h M a hm
    rw [E_eq_image_inv hm]
    obtain ⟨c,hc⟩ := h M⁻¹ a (Matrix.isUnit_nonsing_inv_det M hm)
    exact ⟨c,ProgramChain.produces (hp M a hm) hc⟩

theorem uniform_iff_image :
    UniformEllipsoidFlatness ↔ ∃ s : Solver, ∀ d, ImageCorrect s d := by
  obtain ⟨p,hp⟩ := transport
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨_,fun d => (hp s d).1 (hs d)⟩
  · rintro ⟨s,hs⟩
    exact ⟨_,fun d => (hp s d).2 (hs d)⟩

theorem image_range (d : ℕ) : ∃ s : Solver, ∀ n ≤ d, ImageCorrect s n := by
  obtain ⟨p,hp⟩ := transport
  obtain ⟨s,hs⟩ := SharpRange.correct d
  exact ⟨_,fun n hn => (hp s n).1 (hs n hn)⟩

/-- The dimension parameter is fixed before choosing the solver. -/
theorem original_image (n : ℕ) : Nonempty (RationalEllipsoidFlatnessAlgorithm n) := by
  obtain ⟨s,hs⟩ := image_range n
  exact original_99_of_image ⟨s,hs n le_rfl⟩

end FlatnessBits.Forward.Elim
