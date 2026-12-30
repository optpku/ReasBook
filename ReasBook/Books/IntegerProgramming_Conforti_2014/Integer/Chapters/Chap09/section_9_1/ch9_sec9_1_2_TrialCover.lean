/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformGrid

namespace FlatnessBits.TrialCover
open RationalGrid FlatnessGeometry FlatnessSupport FrameBody

def candidates (n k : ℕ) := (List.range (k+1)).flatMap (grid n)

def Covers (n k : ℕ) := ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
  Normal (rational_matrix_polyhedron A b) →
  ∃ p ∈ candidates n k, ExactRounding.check A b p.1 p.2 = true

theorem covered (n : ℕ) : ∃ k, Covers n k := by
  obtain ⟨k,hk⟩ := UniformGrid.cover n
  refine ⟨k,?_⟩
  intro m A b h
  let K := rationalMatrixPolyhedronConvexBody A b (UniformGrid.full h) (UniformGrid.compact A b h)
  obtain ⟨j,hj,p,hp,hC,hi,ho⟩ := hk K h
  exact ⟨p,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),hp⟩,
    (ExactRounding.check_iff A b _ _).mpr ⟨hC,hi,ho⟩⟩

end FlatnessBits.TrialCover
