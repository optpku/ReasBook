/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_JobRoute

namespace FlatnessBits.JobAnswer
open BranchSearch Polynomial DescentControl
open ProjectionPolynomial (size)
open JobShared (dispatch delivered)
open LevelAnswer (Correct)
variable {m : ℕ}

/-- One finite program from a shared header and child pairs to the certificate. -/
def machine := dispatch LevelAnswer.finish

theorem returned (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin 1 → ℤ) (hd : Eligible A b d) :
    ∃ y, machine.Emits (DescentShared.raw A b d) y ∧ Correct A b y := by
  obtain ⟨rs,hr,he⟩ := LevelResults.result DescentExit.leaf_ok A b hc d hd
  obtain ⟨y,hy,ha⟩ := LevelAnswer.extracted A b rs hr
  exact ⟨y,delivered A b d (BitRoutine.chain he hy),ha⟩

def solve := FieldInput.applyRoutine 0 machine

theorem solved : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ y t, solve (DirectionBits.input A b d) = some (y,t) ∧ Correct A b y ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := FieldInput.measured 0 machine
  refine ⟨p,?_⟩
  intro m A b hc d hd
  obtain ⟨y,he,ha⟩ := returned A b hc d hd
  obtain ⟨t,ht,_,bt⟩ := hp A b hc d hd y he
  exact ⟨_,_,ht,ha,bt⟩

def search := LayerWireRoute.route solve [true]

theorem searched : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    interior (rational_matrix_polyhedron A b) = ∅ →
    ∃ y t, search (system A b) = some (y,t) ∧ Correct A b y ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q,hq⟩ := solved
  obtain ⟨p,hp⟩ := LayerWireLimit.certified 0 solve [true] q
  refine ⟨p,?_⟩
  intro m A b hc hi
  apply hp A b (Correct A b) hc hi
  · intro e
    exact .inr ⟨by rw [contains_integral_point_iff]; simp [e],rfl⟩
  · exact fun i h => hq A b hc _ (.inl ⟨i,h,rfl⟩)

end FlatnessBits.JobAnswer
