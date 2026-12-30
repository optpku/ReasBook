/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldInput

namespace FlatnessBits.JobRoute
open BranchSearch Polynomial DescentControl
open DescentJobs (jobs runner)
open ProjectionPolynomial (size)
open FieldInput (applyRoutine measured)
open JobShared (dispatch delivered)
variable {m n : ℕ}

def prepare (n : ℕ) := applyRoutine n JobProgram.machine

theorem prepared (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ t, prepare n (DirectionBits.input A b d) = some (jobs A b d,t) ∧
      LayerWireCover.Cover A b d (jobs A b d) ∧ (jobs A b d).length < t ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := measured n JobProgram.machine
  refine ⟨p,?_⟩
  intro m A b hc d hd
  obtain ⟨t,ht,lt,bt⟩ := hp A b hc d hd _ (JobShared.expanded A b d)
  exact ⟨_,ht,LayerWireCover.covered A b hc d hd,lt,bt⟩

def fixed (n : ℕ) := LayerWireRoute.route (prepare n) []

theorem descended (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    interior (rational_matrix_polyhedron A b) = ∅ →
    ∃ y t, fixed n (system A b) = some (y,t) ∧ LevelFixed.Correct A b y ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q,hq⟩ := prepared n
  obtain ⟨p,hp⟩ := LayerWireLimit.certified n (prepare n) [] q
  refine ⟨p,?_⟩
  intro m A b hc hi
  apply hp A b (LevelFixed.Correct A b) hc hi
  · intro e
    exact .inl ⟨rfl,by ext z; simp [points,e]⟩
  · intro i h
    obtain ⟨t,ht,_,_,bt⟩ := hq A b hc (FixedProjection.direction A i) (.inl ⟨i,h,rfl⟩)
    exact ⟨_,t,ht,LevelFixed.one A b hc i h,bt⟩

theorem split_exact {f : BitRoutine} (hf : DescentExit.Implements n f)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin (n+1) → ℤ) (hd : Eligible A b d) :
    ∃ rs, LevelResults.Exact A b rs ∧
      (dispatch (runner f)).Emits (DescentShared.raw A b d) (PortProject.packets rs) := by
  obtain ⟨rs,hr,he⟩ := LevelResults.result hf A b hc d hd
  exact ⟨rs,hr,delivered A b d he⟩

end FlatnessBits.JobRoute
