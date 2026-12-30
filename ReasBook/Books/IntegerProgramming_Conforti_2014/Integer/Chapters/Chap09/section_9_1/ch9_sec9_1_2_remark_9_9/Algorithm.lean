/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Ellipsoid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.GeometryBridge

namespace FlatnessBits

open FlatnessGeometry

def encodeSharp {n : ℕ} {P : Set (Fin n → ℝ)}
    (c : Sum (IntegralPointCertificate P) (EllipsoidFlatDirectionCertificate P)) : Bits :=
  encodeAnswer (c.map (fun z ↦ z.1) (fun d ↦ d.1.1))

def EllipsoidCorrect (s : Solver) (n : ℕ) : Prop :=
  ∀ (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ), IsUnit C.det →
    ∃ c : Sum (IntegralPointCertificate (E C a)) (EllipsoidFlatDirectionCertificate (E C a)),
      s.Produces (system C a) (encodeSharp c)

/-- The uniform algorithmic part of Remark 9.9 remains open. -/
def UniformEllipsoidFlatness : Prop := ∃ s : Solver, ∀ n, EllipsoidCorrect s n

/-- In dimension zero the unique vector has an empty payload. It takes
one step to emit the point tag and another to halt. -/
noncomputable def originSolver : Solver := ⟨[.emit false 1, .halt], Polynomial.C 2⟩

theorem originSolver_runs (x : Bits) : originSolver.Produces x [false] := by
  unfold Solver.Produces Produces originSolver
  simp only [Polynomial.eval_C]
  exact ⟨2, rfl⟩

theorem ellipsoid_zero : EllipsoidCorrect originSolver 0 := by
  intro C a _
  let z : Fin 0 → ℤ := fun _ ↦ 0
  have hz : Int.cast ∘ z ∈ E C a := by
    rw [show (Int.cast ∘ z : Fin 0 → ℝ) = (fun i ↦ (a i : ℝ)) from Subsingleton.elim _ _]
    exact FlatnessSupport.center_mem_euclideanEllipsoid _ _
  refine ⟨.inl ⟨z, hz⟩, ?_⟩
  change originSolver.Produces _ (false :: vector z)
  simpa only [vector, List.ofFn_zero, List.flatMap_nil] using originSolver_runs (system C a)

end FlatnessBits
