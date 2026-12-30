/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpProgram

namespace FlatnessBits.FixedChapterNine
open Binary BitRoutine Polynomial

/-- Section 9.1.2, Theorem 9.10, with one finite pair of programs per dimension. -/
theorem theorem_9_10 (n : ℕ) : FixedDimensionFlatness n := by
  obtain ⟨q,hq⟩ := SharpProgram.correct n
  exact FixedRounding.flat hq

theorem two_stages (n : ℕ) :
    ∃ (s : Pipeline) (p : Polynomial ℕ), RoundingCorrect s.first n ∧
      EllipsoidCorrect s.second n ∧ ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
          (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
        s.runPair (system A b) (s.bound.eval (system A b).length) = some (encodeCertificate c,t) ∧
          (encodeCertificate c).length < t ∧
          t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨r,hr⟩ := FixedRounding.correct n
  obtain ⟨q,hq⟩ := SharpProgram.correct n
  obtain ⟨p,hp⟩ := (Pipeline.mk r q).uniform_textbook_cost
  refine ⟨⟨r,q⟩,p,hr,hq,?_⟩
  intro m A b hi hc
  obtain ⟨c,h⟩ := polytope_of_rounding_and_ellipsoid hr hq A b hi hc
  exact ⟨c,hp A b hc _ h⟩

/-- No interior or compactness premise is needed in the exercise. -/
theorem search (n : ℕ) :
    LenstraSearch n ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
        ChildAnswers.Correct A b y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size A b) :=
  CutProject.search n (fun i _ => theorem_9_10 (i + 1))

theorem exercise_9_10 (n : ℕ) : LenstraSearch n := (search n).1

end FlatnessBits.FixedChapterNine
