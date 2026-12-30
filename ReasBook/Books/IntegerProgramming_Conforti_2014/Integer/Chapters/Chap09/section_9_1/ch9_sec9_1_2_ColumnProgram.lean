/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnInput

/-! Extract selected columns of a canonical system. The runnable program
reads both dimension headers, the variable-length rational entries and the
right-hand side without caller-provided counters or row boundaries. -/
namespace FlatnessBits.ColumnProgram
open Polynomial FramePair ColumnInput

variable (d : ℕ) (f : ℕ → Bool) (rhs : Bool)

def code := ProgramChain.chain TableInput.code
  (ProgramChain.chain ColumnInput.code (ColumnMachine.code d f rhs))

noncomputable def solver := ProgramChain.compose TableInput.solver
  (ProgramChain.compose ColumnInput.solver (ColumnMachine.solver f rhs d))

def output (s : SystemReader.Input) :=
  ColumnMachine.output f rhs record (rowsOf s) (rhsOf s)

theorem produces (s : SystemReader.Input) :
    (solver s.n f rhs).Produces s.encode (output f rhs s) :=
  ProgramChain.produces (TableInput.produces s) (ProgramChain.produces
    (ColumnInput.produces s) (ColumnMachine.produces f rhs record _ _))

def fuel (n : ℕ) :=
  let a := 4*n+2
  let b := 62*a+24
  3*b+2 + ProgramChain.allowance a b+1 + ProgramChain.allowance n a+1

theorem fuel_eq (n : ℕ) : (solver d f rhs).bound.eval n = fuel n := by
  dsimp only [solver,ProgramChain.compose]
  rw [ProgramChain.budget_eval,ProgramChain.budget_eval]
  simp only [fuel,ColumnMachine.solver,ColumnInput.solver,TableInput.solver,
    eval_add,eval_mul,eval_X,eval_ofNat]

theorem code_eq : (solver d f rhs).code = code d f rhs := by
  dsimp only [solver,ProgramChain.compose,code,TableInput.solver,ColumnInput.solver,
    ColumnMachine.solver]

theorem measured (s : SystemReader.Input) : ∃ t,
    run (code s.n f rhs) s.encode (fuel s.encode.length) = some (output f rhs s,t) ∧
    (output f rhs s).length < t ∧ t ≤ fuel s.encode.length := by
  rw [← fuel_eq s.n f rhs,← code_eq]
  exact Solver.measured (produces f rhs s)

theorem textbook : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ), ∃ t,
    run (code d f rhs) (system A b) (fuel (system A b).length) =
      some (output f rhs ⟨m,d,A,b⟩,t) ∧ t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨(solver d f rhs).bound.comp (5*X+C (2*d.size+2)),?_⟩
  intro m A b
  obtain ⟨t,ht,_,hb⟩ := measured f rhs ⟨m,d,A,b⟩
  refine ⟨t,ht,hb.trans ?_⟩
  rw [← fuel_eq d f rhs,eval_comp]
  apply evalMono
  simp only [eval_mul,eval_ofNat,eval_X,eval_add,eval_C,SystemReader.Input.encode]
  have := (size_bounds A b).2
  omega

end FlatnessBits.ColumnProgram
