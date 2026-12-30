/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisCost

/-! The same sandwich can be output using either of its two rational
matrices. The translations are uniform, and execute on the produced bits. -/
namespace FlatnessBits.OuterRounding
open Columns FlatnessGeometry Polynomial
attribute [local irreducible] SystemScale.routine AxisIdentity.start

def Correct (s : Solver) (n : ℕ) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (C : Shape n) (a : Fin n → ℚ), IsUnit C.det ∧
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      s.Produces (system A b) (system C a)

theorem conversion : ∃ f g : Solver, ∀ {d : ℕ} (M : Shape d) (a : Fin d → ℚ),
    f.Produces (system M a) (system (innerMatrix M) a) ∧
    g.Produces (system (innerMatrix M) a) (system M a) := by
  obtain ⟨p,hp⟩ := (SystemScale.routine false).polynomial
  obtain ⟨q,hq⟩ := (SystemScale.routine true).polynomial
  exact ⟨⟨(SystemScale.routine false).code,p⟩,⟨(SystemScale.routine true).code,q⟩,
    fun M a => ⟨BitRoutine.to_solver p hp (SystemScale.inward M a),
      BitRoutine.to_solver q hq (SystemScale.outward M a)⟩⟩

theorem uniform_iff :
    (∃ s : Solver, ∀ n, Correct s n) ↔ (∃ s : Solver, ∀ n, RoundingCorrect s n) := by
  obtain ⟨f,g,h⟩ := conversion
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨ProgramChain.compose s f,?_⟩
    intro n m A b hi hc
    obtain ⟨M,a,hd,hin,hout,he⟩ := hs n A b hi hc
    exact ⟨M,a,hd,hin,hout,ProgramChain.produces he (h M a).1⟩
  · rintro ⟨s,hs⟩
    refine ⟨ProgramChain.compose s g,?_⟩
    intro n m A b hi hc
    obtain ⟨M,a,hd,hin,hout,he⟩ := hs n A b hi hc
    exact ⟨M,a,hd,hin,hout,ProgramChain.produces he (h M a).2⟩

/-- The first program includes the composition overhead, not just the
two separate executions. The second program receives the inner matrix. -/
theorem measured (s : Solver) :
    ∃ r : Solver, ∃ p : Polynomial ℕ, ∀ {n : ℕ}, Correct s n →
      RoundingCorrect r n ∧
      ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        (interior (rational_matrix_polyhedron A b)).Nonempty →
        IsCompact (rational_matrix_polyhedron A b) →
        ∃ (M : Shape n) (a : Fin n → ℚ) (t : ℕ),
          IsUnit M.det ∧ E (innerMatrix M) a ⊆ rational_matrix_polyhedron A b ∧
          rational_matrix_polyhedron A b ⊆ E M a ∧
          s.Produces (system A b) (system M a) ∧
          (system (innerMatrix M) a).length < t ∧
          t ≤ p.eval (rational_linear_system_encoding_size A b) ∧
          ∀ k, run r.code (system A b) k =
            if t ≤ k then some (system (innerMatrix M) a,t) else none := by
  obtain ⟨f,_,hf⟩ := conversion
  let r := ProgramChain.compose s f
  refine ⟨r,r.bound.comp (7 * X + 2),?_⟩
  intro n hs
  constructor
  · intro m A b hi hc
    obtain ⟨M,a,hd,hin,hout,he⟩ := hs A b hi hc
    exact ⟨M,a,hd,hin,hout,ProgramChain.produces he (hf M a).1⟩
  · intro m A b hi hc
    obtain ⟨M,a,hd,hin,hout,he⟩ := hs A b hi hc
    have hr : r.Produces (system A b) (system (innerMatrix M) a) :=
      ProgramChain.produces he (hf M a).1
    obtain ⟨t,ht,hl,hb⟩ := Solver.measured hr
    refine ⟨M,a,t,hd,hin,hout,he,hl,hb.trans ?_,ChapterNineCost.single ht⟩
    rw [eval_comp,eval_add,eval_mul,eval_X,eval_ofNat,eval_ofNat]
    exact evalMono _ (compact_size_bound A b hc)

end FlatnessBits.OuterRounding
