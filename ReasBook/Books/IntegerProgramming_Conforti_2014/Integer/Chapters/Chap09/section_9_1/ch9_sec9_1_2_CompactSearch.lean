/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoxProgram
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10

/-! Exact reduction of the original search goal to compact systems.
The second machine sees no parameters from the first one. Its input
is the canonical bounded word on the stack. The combined program pays
for every stack move, including the transfer between the two programs. -/
namespace FlatnessBits.CompactSearch
open BranchSearch.BoxReduction Polynomial

def Correct (s : Solver) (n : ℕ) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    (∃ z : IntegralPointCertificate (rational_matrix_polyhedron A b),
      s.Produces (system A b) (false :: vector z.1)) ∨
    (¬ contains_integral_point (rational_matrix_polyhedron A b) ∧
      s.Produces (system A b) [true])

def code (n : ℕ) (next : Program) : Program :=
  ProgramChain.chain (BoxProgram.routine n).code next

private theorem compose {p : BitRoutine} {q : Polynomial ℕ} {s : Solver} {x y z : Bits}
    (hq : ∀ l, q.eval l = p.fuel l) (hx : p.Emits x y) (hy : s.Produces y z) :
    (Solver.mk (ProgramChain.chain p.code s.code) (ProgramChain.budget q s.bound)).Produces x z :=
  ProgramChain.produces (BitRoutine.to_solver q hq hx) hy

theorem transfer (n : ℕ) (next : Solver) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (ys : Bits),
      next.Produces (system (matrix A) (boundedRhs A b)) ys →
        (Solver.mk (code n next.code) p).Produces (system A b) ys := by
  obtain ⟨q, hq⟩ := (BoxProgram.routine n).polynomial
  refine ⟨ProgramChain.budget q next.bound, ?_⟩
  intro m A b ys hy
  exact compose (p := BoxProgram.routine n) (s := next) hq (BoxProgram.emits A b) hy

theorem lift {n : ℕ} {s : Solver} (h : Correct s n) :
    ∃ p : Polynomial ℕ, FeasibilityCorrect ⟨code n s.code, p⟩ n := by
  obtain ⟨p, hp⟩ := transfer n s
  refine ⟨p, ?_⟩
  intro m A b
  rcases h (matrix A) (boundedRhs A b) (compact A b (radius A b)) with
    ⟨z, hz⟩ | ⟨hn, ht⟩
  · exact Or.inl ⟨⟨z.1, original A b _ z.2⟩, hp A b _ hz⟩
  · exact Or.inr ⟨fun hf ↦ hn ((feasible_iff A b).mpr hf), hp A b _ ht⟩

theorem search_iff (n : ℕ) : LenstraSearch n ↔ ∃ s : Solver, Correct s n := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun A b _ ↦ hs A b⟩
  · rintro ⟨s, hs⟩
    obtain ⟨p, hp⟩ := lift hs
    exact ⟨⟨_, p⟩, hp⟩

end FlatnessBits.CompactSearch
