/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RecordSign

/-! Apply one fixed program to every coefficient and right-hand side,
including the data transfers from the original system. -/
namespace FlatnessBits.TableSigns
open Binary Polynomial FramePair SystemFrames

def output (put : ℚ → Bits) (s : SystemReader.Input) :=
  natural s.m ++ natural s.n ++ (entries s).flatMap put

noncomputable def transform (p : Solver) :=
  ProgramChain.compose TableInput.solver
    (FrameTail.lift (FrameTail.lift (FrameMachine.listSolver false p)))

def compile (p : Program) :=
  ProgramChain.chain TableInput.code (FrameTail.code (FrameTail.code (FrameMachine.code true false p)))

theorem transform_spec {p : Solver} (put : ℚ → Bits)
    (h : ∀ q, p.Produces (record q) (put q)) (s : SystemReader.Input) :
    (transform p).Produces s.encode (output put s) := by
  have hm : (FrameMachine.listSolver false p).Produces
      ((entries s).flatMap (frame ∘ record)) ((entries s).flatMap put) :=
    FrameMachine.list_spec false record put (entries s) h
  refine ProgramChain.produces (TableInput.produces s) ?_
  rw [TableOutput.input,output,List.append_assoc,List.append_assoc,natural_frame,natural_frame]
  exact FrameTail.produces _ (FrameTail.produces _ hm)

theorem roundtrip (s : SystemReader.Input) :
    (transform fieldSolver).Produces s.encode s.encode := by
  have he : output rational s = s.encode := (encode s).symm
  exact he ▸ transform_spec rational field_spec s

noncomputable def solver := transform RecordSign.solver
def code := compile RecordSign.code
def signs := output RecordSign.result

theorem produces (s : SystemReader.Input) : solver.Produces s.encode (signs s) :=
  transform_spec _ RecordSign.produces s

def fuel (n : ℕ) :=
  let a := 4*n+2
  a*(2*a+4*(2*a+5)+2)+2+2*a+2*a + ProgramChain.allowance n a+1

theorem fuel_eq (n : ℕ) : solver.bound.eval n = fuel n := by
  dsimp only [solver,transform,ProgramChain.compose]
  rw [ProgramChain.budget_eval]
  simp only [TableInput.solver,FrameTail.lift,FrameMachine.listSolver,RecordSign.solver,
    eval_add,eval_mul,eval_X,eval_ofNat,fuel]

theorem code_eq : solver.code = code := by
  dsimp only [solver,transform,ProgramChain.compose,TableInput.solver,FrameTail.lift,
    FrameMachine.listSolver,RecordSign.solver,code,compile]

theorem measured (s : SystemReader.Input) : ∃ t,
    run code s.encode (fuel s.encode.length) = some (signs s,t) ∧
    (signs s).length < t ∧ t ≤ fuel s.encode.length := by
  rw [← fuel_eq,← code_eq]
  exact Solver.measured (produces s)

theorem textbook (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ), ∃ t,
    run code (system A b) (fuel (system A b).length) = some (signs ⟨m,d,A,b⟩,t) ∧
    t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨solver.bound.comp (5*X+C (2*d.size+2)),?_⟩
  intro m A b
  obtain ⟨t,ht,_,hb⟩ := measured ⟨m,d,A,b⟩
  refine ⟨t,ht,hb.trans ?_⟩
  rw [← fuel_eq,eval_comp]
  apply evalMono
  simp only [eval_mul,eval_ofNat,eval_X,eval_add,eval_C,SystemReader.Input.encode]
  have := (size_bounds A b).2
  omega

end FlatnessBits.TableSigns
