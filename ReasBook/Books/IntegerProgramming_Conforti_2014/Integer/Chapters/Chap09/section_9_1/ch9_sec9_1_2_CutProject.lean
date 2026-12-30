/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutChild
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowInspect

namespace FlatnessBits.CutProject
open Binary BitRoutine FieldOps RowProduct Polynomial BranchSearch

def routine (n : ℕ) := LevelAssembly.routine n (CutAffine.basis n) (CutChild.routine n)

theorem projects (n : ℕ) : StageSelect.Projects n (routine n) := by
  apply LevelAssembly.projects
  intro m A b hc d hd j hj
  exact ⟨CutAffine.basis_ok A b d,CutChild.written A b d j⟩

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (d : Fin (n + 1) → ℤ),
    IsCompact (rational_matrix_polyhedron A b) → DescentControl.Eligible A b d →
    ∃ t, IndexedCode.compute (routine n) (DirectionBits.input A b d) =
      some (DescentShared.raw A b d,t) ∧
      (DescentShared.raw A b d).length < t ∧
      t ≤ p.eval (ProjectionPolynomial.size A b d) := by
  obtain ⟨p,hp⟩ := (routine n).polynomial
  refine ⟨p.comp (5 * X + C (2 * (n + 1).size + 3)),?_⟩
  intro m A b d hc hd
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (projects n A b hc d hd)
  refine ⟨t,ht,hl,hb.trans ?_⟩
  rw [← hp,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  apply evalMono
  rw [DirectionBits.input,List.length_append,SignedSum.frame_size,DirectionBits.length,
    ProjectionPolynomial.size]
  have := (size_bounds A b).2
  omega

theorem search (n : ℕ) (hf : ∀ i < n, FixedDimensionFlatness (i + 1)) :
    LenstraSearch n ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
        ChildAnswers.Correct A b y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size A b) :=
  RowInspect.search n (fun i _ => ⟨_,projects i⟩) hf

theorem from_components (n : ℕ)
    (hr : ∀ i < n, ∃ p : Solver, RoundingCorrect p (i + 1))
    (he : ∀ i < n, ∃ q : Solver, EllipsoidCorrect q (i + 1)) :
    LenstraSearch n := by
  refine (search n ?_).1
  intro i hi
  obtain ⟨p,hp⟩ := hr i hi
  obtain ⟨q,hq⟩ := he i hi
  exact ⟨⟨p,q⟩,polytope_of_rounding_and_ellipsoid hp hq⟩

end FlatnessBits.CutProject
