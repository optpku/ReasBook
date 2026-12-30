/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemFrames

/-! Write a full system from separately framed numerator and denominator
words. The dimensions are already self-delimiting. The same program
handles all matrix shapes and all word lengths. -/
namespace FlatnessBits.TableOutput
open Binary Polynomial FramePair SystemFrames

def input (s : SystemReader.Input) :=
  natural s.m ++ natural s.n ++ (entries s).flatMap (frame ∘ record)

def code := FrameTail.code (FrameTail.code (FrameMachine.code true false fieldCode))

noncomputable def solver :=
  FrameTail.lift (FrameTail.lift (FrameMachine.listSolver false fieldSolver))

theorem produces (s : SystemReader.Input) : solver.Produces (input s) s.encode := by
  have h : (FrameMachine.listSolver false fieldSolver).Produces
      ((entries s).flatMap (frame ∘ record)) ((entries s).flatMap rational) :=
    FrameMachine.list_spec false record rational (entries s) field_spec
  rw [input,encode,List.append_assoc,List.append_assoc,natural_frame,natural_frame]
  exact FrameTail.produces _ (FrameTail.produces _ h)

theorem length (s : SystemReader.Input) : (input s).length ≤ 5*s.encode.length := by
  have h := list_bound (entries s) record 2 record_length
  simp only [input,encode,List.length_append]
  omega

def fuel (n : ℕ) := n*(2*n+4*fieldFuel n+2)+2+2*n+2*n

theorem fuel_eq (n : ℕ) : solver.bound.eval n = fuel n := by
  simp only [solver,FrameTail.lift,FrameMachine.listSolver,eval_add,eval_mul,eval_ofNat,
    eval_X,field_eval,fuel]

theorem measured (s : SystemReader.Input) : ∃ t,
    run code (input s) (fuel (input s).length) = some (s.encode,t) ∧
    s.encode.length < t ∧ t ≤ fuel (input s).length := by
  rw [← fuel_eq]
  have he : fieldSolver.code = fieldCode := by
    dsimp only [fieldSolver,pair,ProgramChain.compose,FrameTail.lift,FrameMachine.headSolver,
      unsigned,SignedOutput.solver,fieldCode]
  have eq : solver.code = code := congrArg (fun p ↦ FrameTail.code (FrameTail.code
    (FrameMachine.code true false p))) he
  rw [← eq]
  exact Solver.measured (produces s)

theorem textbook (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ), ∃ t,
    let xs := input ⟨m,d,A,b⟩
    run code xs (fuel xs.length) = some (system A b,t) ∧
    t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨solver.bound.comp (5*(5*X+C (2*d.size+2))),?_⟩
  intro m A b
  obtain ⟨t,ht,_,hb⟩ := measured ⟨m,d,A,b⟩
  refine ⟨t,ht,hb.trans ?_⟩
  rw [← fuel_eq,eval_comp]
  apply evalMono
  simp only [eval_mul,eval_ofNat,eval_X,eval_add,eval_C]
  exact (length _).trans (Nat.mul_le_mul_left 5 (by
    change (system A b).length ≤ _
    have := (size_bounds A b).2
    omega))

def checkCode := ProgramChain.chain (FrameMachine.code false true code) compareCode

noncomputable def checker :=
  ProgramChain.compose (FrameMachine.headSolver true solver) equality

theorem check_spec (s : SystemReader.Input) (ys : Bits) :
    checker.Produces (frame (input s) ++ ys) [decide (s.encode = ys)] :=
  ProgramChain.produces (FrameMachine.head_spec true ys (produces s)) (FramePair.compare _ _)

end FlatnessBits.TableOutput
