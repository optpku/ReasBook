/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LineBounds
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LineSharp

namespace FlatnessBits.LineComplete
open Binary BitRoutine Polynomial

theorem flat : FixedDimensionFlatness 1 := by
  obtain ⟨p,hp⟩ := LineBounds.correct
  obtain ⟨q,hq⟩ := LineSharp.correct
  exact ⟨⟨p,q⟩,polytope_of_rounding_and_ellipsoid hp hq⟩

theorem measured :
    ∃ (s : Pipeline) (p : Polynomial ℕ), RoundingCorrect s.first 1 ∧
      EllipsoidCorrect s.second 1 ∧ ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
          (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
        s.runPair (system A b) (s.bound.eval (system A b).length) = some (encodeCertificate c,t) ∧
          (encodeCertificate c).length < t ∧
          t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := LineBounds.correct
  obtain ⟨q,hq⟩ := LineSharp.correct
  obtain ⟨bound, hb⟩ := (Pipeline.mk p q).uniform_textbook_cost
  refine ⟨⟨p,q⟩,bound,hp,hq,?_⟩
  intro m A b hf hc
  obtain ⟨c,h⟩ := polytope_of_rounding_and_ellipsoid hp hq A b hf hc
  exact ⟨c,hb A b hc _ h⟩

theorem search (n : ℕ) (hf : ∀ k, 2 ≤ k → k ≤ n → FixedDimensionFlatness k) :
    LenstraSearch n ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
        ChildAnswers.Correct A b y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  apply CutProject.search
  intro i hi
  cases i with
  | zero => exact flat
  | succ i => exact hf _ (by omega) (by omega)

theorem unrestricted :
    LenstraSearch 1 ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
        ChildAnswers.Correct A b y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size A b) :=
  search 1 (by intro k hk h; omega)

end FlatnessBits.LineComplete
