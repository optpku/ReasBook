/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_3_lemma_9_11

open scoped Matrix

namespace FlatnessBits

variable {m n k : ℕ}

/-- Executable reconstruction in (9.9), given the translation and tail columns
retained at elimination time. -/
def restore (D : Matrix (Fin n) (Fin k) ℤ) (x₀ : Fin n → ℤ) (y : Fin k → ℤ) :
    Fin n → ℤ := x₀ + D *ᵥ y

/-- Each node of a backtracking path carries the inclusion needed to
reconstruct a solution. Proof arguments are erased by the evaluator. -/
structure Recovery (Q : Set (Fin k → ℝ)) (P : Set (Fin n → ℝ)) where
  recover : (Fin k → ℤ) → (Fin n → ℤ)
  correct : ∀ y, Int.cast ∘ y ∈ Q → Int.cast ∘ recover y ∈ P

def Recovery.done (P : Set (Fin n → ℝ)) : Recovery P P := ⟨id, fun _ h ↦ h⟩

def Recovery.step {Q : Set (Fin k → ℝ)} {R : Set (Fin n → ℝ)} {P : Set (Fin (n + 1) → ℝ)}
    (prev : Recovery Q R) (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (x₀ : Fin (n + 1) → ℤ)
    (correct : ∀ y, Int.cast ∘ y ∈ R → Int.cast ∘ restore D x₀ y ∈ P) : Recovery Q P :=
  ⟨fun y ↦ restore D x₀ (prev.recover y), fun y hy ↦ correct _ (prev.correct y hy)⟩

/-- Every reduced-system witness yields both the original inequalities
and the branching hyperplane, including the nonzero translation. -/
theorem restore_spec (A : Matrix (Fin m) (Fin (k + 1)) ℚ) (b : Fin m → ℚ)
    (α : Fin (k + 1) → ℤ) (β : ℤ)
    (D : Matrix (Fin (k + 1)) (Fin k) ℤ) (x₀ : Fin (k + 1) → ℤ)
    (param : {x : Fin (k + 1) → ℤ | α ⬝ᵥ x = β} =
      Set.range (fun y : Fin k → ℤ ↦ x₀ + D *ᵥ y)) (y : Fin k → ℤ)
    (hy : Int.cast ∘ y ∈ rational_matrix_polyhedron (A * D.map (Int.castRingHom ℚ))
      (fun i ↦ b i - (A *ᵥ fun j ↦ (x₀ j : ℚ)) i)) :
    Int.cast ∘ restore D x₀ y ∈ rational_matrix_polyhedron A b ∩ integer_hyperplane α (β : ℚ) := by
  refine ⟨(tailColumnsPolyhedronMembership_iff A b D x₀ y).2 hy,
    (cast_mem_integer_hyperplane_iff α β _).2 ?_⟩
  change restore D x₀ y ∈ {x : Fin (k + 1) → ℤ | α ⬝ᵥ x = β}
  rw [param]
  exact ⟨y, rfl⟩

theorem extend_recovery (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (α : Fin (n + 1) → ℤ) (β : ℤ) (hα : is_primitive_integer_vector α) :
    ∃ (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (x₀ : Fin (n + 1) → ℤ),
      ∀ {k : ℕ} {Q : Set (Fin k → ℝ)},
      Recovery Q (rational_matrix_polyhedron (A * D.map (Int.castRingHom ℚ))
        (fun i ↦ b i - (A *ᵥ fun j ↦ (x₀ j : ℚ)) i)) →
      Nonempty (Recovery Q (rational_matrix_polyhedron A b)) := by
  obtain ⟨D, x₀, hp⟩ := primitiveHyperplaneSolutionSet_eq_range_tailColumns α β hα
  refine ⟨D, x₀, ?_⟩
  intro k Q path
  exact ⟨.step path D x₀ (fun y hy ↦ (restore_spec A b α β D x₀ hp y hy).1)⟩

/-- A decision tag alone is insufficient on positive inputs. The machine
must write every bit of an actual witness. -/
def FeasibilityCorrect (s : Solver) (n : ℕ) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (∃ z : IntegralPointCertificate (rational_matrix_polyhedron A b),
      s.Produces (system A b) (false :: vector z.1)) ∨
    (¬ contains_integral_point (rational_matrix_polyhedron A b) ∧
      s.Produces (system A b) [true])

theorem witness_of_feasible {s : Solver} (h : FeasibilityCorrect s n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      s.Produces (system A b) (false :: vector z) := by
  rcases h A b with ⟨z, hz⟩ | ⟨hn, _⟩
  · refine ⟨z.1, ⟨z.2, hz⟩, ?_⟩
    intro w hw
    exact vector_injective (List.cons.inj (Produces.unique hw.2 hz)).2
  · exact (hn hf).elim

theorem negative_iff {s : Solver} (h : FeasibilityCorrect s n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    s.Produces (system A b) [true] ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  rcases h A b with ⟨z, hz⟩ | ⟨hn, ht⟩
  · constructor
    · intro ht
      cases Produces.unique ht hz
    · intro hn
      exact (hn (contains_integral_point_iff.mpr ⟨z.1, z.2⟩)).elim
  · exact iff_of_true ht hn

/-- Open computational goal of Exercise 9.10, including the search and
the cost of producing the elimination data and writing the final witness. -/
def LenstraSearch (n : ℕ) : Prop := ∃ s : Solver, FeasibilityCorrect s n

end FlatnessBits
