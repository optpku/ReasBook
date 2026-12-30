/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialScan
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LineComplete

namespace FlatnessBits.FixedRounding
open Binary BitRoutine Polynomial FlatnessGeometry TrialCover
open scoped Matrix
attribute [local irreducible] SimplexNormalize.routine TrialScan.scan

/-- Dimension and grid cutoff are compiled into the program. Neither the number of
rows nor any bound on the rational input coefficients is fixed here. -/
def routine (n k : ℕ) := (SimplexNormalize.routine n).seq (TrialScan.scan (candidates n k))

variable {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem emitted (hk : Covers n k) (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ y, FrameRounding.Valid A b y ∧ (routine n k).Emits (system A b) y := by
  obtain ⟨u,z,hd,hn,hf⟩ := SimplexNormalize.emitted A b hi hc
  obtain ⟨p,hp,hs⟩ := TrialScan.accepted (A * FrameDet.matrix u z) (b - A *ᵥ u) u z hd
    (candidates n k) (hk _ _ hn)
  exact ⟨_,FrameRounding.transported A b (FrameDet.matrix u z) u p.1 p.2 hd hp,chain hf hs⟩

theorem correct (n : ℕ) : ∃ p : Solver, RoundingCorrect p n := by
  obtain ⟨k,hk⟩ := covered n
  obtain ⟨p,hp⟩ := (routine n k).polynomial
  refine ⟨⟨(routine n k).code,p⟩,?_⟩
  intro m A b hi hc
  obtain ⟨y,⟨D,a,hd,hin,hout,rfl,_⟩,hy⟩ := emitted A b hk hi hc
  exact ⟨D,a,hd,hin,hout,to_solver p hp hy⟩

theorem measured (n : ℕ) : ∃ (k : ℕ) (p : Polynomial ℕ), ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ y t, IndexedCode.compute (routine n k) (system U v) = some (y,t) ∧
      FrameRounding.Valid U v y ∧ y.length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨k,hk⟩ := covered n
  obtain ⟨p,hp⟩ := (routine n k).textbook n
  refine ⟨k,p,?_⟩
  intro m U v hi hc
  obtain ⟨y,hv,hy⟩ := emitted U v hk hi hc
  obtain ⟨t,ht,hl,hb⟩ := hp U v y hy
  exact ⟨y,t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],hv,hl,hb⟩

theorem flat {q : Solver} (hq : EllipsoidCorrect q n) : FixedDimensionFlatness n := by
  obtain ⟨p,hp⟩ := correct n
  exact ⟨⟨p,q⟩,polytope_of_rounding_and_ellipsoid hp hq⟩

theorem search (n : ℕ) (he : ∀ k, 2 ≤ k → k ≤ n → ∃ q : Solver, EllipsoidCorrect q k) :
    LenstraSearch n ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system U v) = some (y,t) ∧
        ChildAnswers.Correct U v y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  apply LineComplete.search
  intro k hk hn
  obtain ⟨q,hq⟩ := he k hk hn
  exact flat hq

end FlatnessBits.FixedRounding
