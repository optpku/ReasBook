/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Algorithm

namespace FlatnessBits

open FlatnessGeometry

/-- The first stage must actually emit the rational INNER matrix and center.
The outer matrix witnesses the inclusions and is never fed to the next stage. -/
def RoundingCorrect (s : Solver) (n : ℕ) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ), IsUnit C.det ∧
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      s.Produces (system A b) (system (innerMatrix C) a)

/-- Conditional reduction for §9.1.2, Theorem 9.10. The second stage's bit
string is already a certificate for the original input, with no postprocessing. -/
theorem polytope_of_rounding_and_ellipsoid {p q : Solver} {n : ℕ}
    (hr : RoundingCorrect p n) (he : EllipsoidCorrect q n) :
    PolytopeCorrect ⟨p, q⟩ n := by
  intro m A b hfull hcompact
  obtain ⟨C, a, hC, hin, hout, hp⟩ := hr A b hfull hcompact
  obtain ⟨c, hq⟩ := he (innerMatrix C) a (innerMatrix_nonsingular hC)
  refine ⟨liftCertificate hC hin hout c, ?_⟩
  unfold encodeCertificate
  rw [liftCertificate_preserves_data]
  exact Pipeline.compose (s := ⟨p,q⟩) hp hq

theorem uniform_of_rounding_and_ellipsoid
    (hr : ∃ p : Solver, ∀ n, RoundingCorrect p n)
    (he : UniformEllipsoidFlatness) : UniformPolytopeFlatness := by
  obtain ⟨p, hp⟩ := hr
  obtain ⟨q, hq⟩ := he
  exact ⟨⟨p,q⟩, fun n ↦ polytope_of_rounding_and_ellipsoid (hp n) (hq n)⟩

/-- Fixed dimension version. No uniformity in n is assumed. -/
def FixedDimensionFlatness (n : ℕ) : Prop := ∃ s : Pipeline, PolytopeCorrect s n

theorem fixed_of_uniform (h : UniformPolytopeFlatness) (n : ℕ) : FixedDimensionFlatness n := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hs n⟩

end FlatnessBits

namespace FlatnessBits

open FlatnessGeometry

/-- The code for the zero-dimensional system writes the two dimension
headers and halts. Both the matrix and the center have empty payloads. -/
noncomputable def emptyRounder : Solver :=
  ⟨[.emit false 1, .emit false 2, .halt], Polynomial.C 3⟩

theorem rounding_zero : RoundingCorrect emptyRounder 0 := by
  intro m A b hf _
  let C : Matrix (Fin 0) (Fin 0) ℚ := 1
  let a : Fin 0 → ℚ := 0
  refine ⟨C, a, by simp [C], ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hf
    intro y _
    rw [Subsingleton.elim y x]
    exact interior_subset hx
  · intro y _
    rw [Subsingleton.elim y (fun i ↦ (a i : ℝ))]
    exact FlatnessSupport.center_mem_euclideanEllipsoid _ _
  · have he : system (innerMatrix C) a = [false,false] := by
      simp [system, natural, rationals]
    rw [he]
    unfold Solver.Produces Produces emptyRounder
    simp only [Polynomial.eval_C]
    exact ⟨3,rfl⟩

theorem flatness_zero : FixedDimensionFlatness 0 :=
  ⟨⟨emptyRounder,originSolver⟩, polytope_of_rounding_and_ellipsoid rounding_zero ellipsoid_zero⟩

theorem zero_case_trace (x : Bits) :
    (Pipeline.mk emptyRounder originSolver).runPair x 5 = some ([false],5) ∧
    (Pipeline.mk emptyRounder originSolver).runPair x 4 = none := ⟨rfl,rfl⟩

end FlatnessBits

namespace FlatnessBits

/-- The dimension header is also bounded uniformly. When there are no rows,
compactness precludes any coordinate projecting onto all of ℝ. -/
theorem compact_size_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    (system A b).length ≤ 7 * rational_linear_system_encoding_size A b + 2 := by
  have h : n ≤ rational_linear_system_encoding_size A b := by
    cases m with
    | zero =>
      by_contra! hn
      let i : Fin n := ⟨0, by omega⟩
      have hi := (hc.image (continuous_apply i)).bddAbove
      apply (not_bddAbove_univ : ¬ BddAbove (Set.univ : Set ℝ))
      apply hi.mono
      intro t _
      refine ⟨fun _ ↦ t, ?_, rfl⟩
      exact fun j ↦ Fin.elim0 j
    | succ m =>
      unfold rational_linear_system_encoding_size rational_matrix_encoding_size
      rw [Fin.sum_univ_succ]
      have := vector_size_ge (A 0)
      omega
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have := (size_bounds A b).2
  omega

/-- One polynomial in the original book encoding, including when both m and n vary.
This theorem applies to successful runs. Totality is a separate obligation. -/
theorem Pipeline.uniform_textbook_cost (s : Pipeline) :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      IsCompact (rational_matrix_polyhedron A b) →
      ∀ z, s.Produces (system A b) z →
        ∃ cost, s.runPair (system A b) (s.bound.eval (system A b).length) = some (z,cost) ∧
          z.length < cost ∧ cost ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨s.bound.comp (Polynomial.C 7 * Polynomial.X + Polynomial.C 2), ?_⟩
  intro m n A b hcompact z h
  obtain ⟨cost, hc⟩ := h
  obtain ⟨_, _, _, _, _, heq, _, hz, hle⟩ := trace hc
  refine ⟨cost, hc, by omega, hle.trans ?_⟩
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C]
  exact evalMono _ (compact_size_bound A b hcompact)

/-- The precise conditional result for the book. Correct procedures for
rounding and for the inner ellipsoid suffice. Execution returns exactly
the certified output and a positive, polynomially bounded total cost. -/
theorem certified_execution {p q : Solver} (hr : ∀ n, RoundingCorrect p n)
    (he : ∀ n, EllipsoidCorrect q n) :
    ∃ bound : Polynomial ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
          (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (cost : ℕ),
        (Pipeline.mk p q).runPair (system A b)
            ((Pipeline.mk p q).bound.eval (system A b).length) = some (encodeCertificate c,cost) ∧
          (encodeCertificate c).length < cost ∧
          cost ≤ bound.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨bound, hbound⟩ := (Pipeline.mk p q).uniform_textbook_cost
  refine ⟨bound, ?_⟩
  intro m n A b hfull hc
  obtain ⟨c, h⟩ := polytope_of_rounding_and_ellipsoid (hr n) (he n) A b hfull hc
  exact ⟨c, hbound A b hc _ h⟩

end FlatnessBits
