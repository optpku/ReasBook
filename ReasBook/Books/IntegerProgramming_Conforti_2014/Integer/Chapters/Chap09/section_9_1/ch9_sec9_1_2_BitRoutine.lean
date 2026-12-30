/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DuplicateInput

/-! Executable fuel for composed programs. The polynomial is used only
for the proof. Each result includes the step count returned by run. -/
namespace FlatnessBits
open Polynomial Binary

structure BitRoutine where
  code : Program
  fuel : ℕ → ℕ
  polynomial : ∃ p : Polynomial ℕ, ∀ n, p.eval n = fuel n

namespace BitRoutine

def Emits (r : BitRoutine) (x y : Bits) : Prop :=
  ∃ t, run r.code x (r.fuel x.length) = some (y,t)

variable {a b : BitRoutine} {x y z : Bits}

theorem measured (h : a.Emits x y) : ∃ t, run a.code x (a.fuel x.length) = some (y,t) ∧
    y.length < t ∧ t ≤ a.fuel x.length := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨_,h₁,h₂⟩ := cost_bounds ht
  exact ⟨t,ht,by simpa using h₂,h₁⟩

theorem from_solver {p : Solver} (e : p.code = a.code) (h : ∀ n, p.bound.eval n = a.fuel n)
    (hp : p.Produces x y) : a.Emits x y := by
  rw [Emits,← e,← h]
  exact hp

theorem to_solver (p : Polynomial ℕ) (hp : ∀ n, p.eval n = a.fuel n)
    (h : a.Emits x y) : (Solver.mk a.code p).Produces x y := by
  change ∃ t, run a.code x (p.eval x.length) = some (y,t)
  rw [hp]
  exact h

def seq (a b : BitRoutine) : BitRoutine where
  code := ProgramChain.chain a.code b.code
  fuel := fun n ↦ b.fuel (a.fuel n) + ProgramChain.allowance n (a.fuel n) + 1
  polynomial := by
    obtain ⟨p,hp⟩ := a.polynomial
    obtain ⟨q,hq⟩ := b.polynomial
    exact ⟨ProgramChain.budget p q,fun n ↦ by rw [ProgramChain.budget_eval,hq,hp]⟩

theorem chain (ha : a.Emits x y) (hb : b.Emits y z) : (seq a b).Emits x z := by
  obtain ⟨p,hp⟩ := a.polynomial
  obtain ⟨q,hq⟩ := b.polynomial
  have h := ProgramChain.produces (to_solver p hp ha) (to_solver q hq hb)
  refine from_solver rfl ?_ h
  intro n
  simp only [ProgramChain.compose,ProgramChain.budget_eval,hq,hp,seq]

def head (tag : Bool) (a : BitRoutine) : BitRoutine where
  code := FrameMachine.code false tag a.code
  fuel := fun n ↦ 2*n+4*a.fuel n+4
  polynomial := by
    obtain ⟨p,hp⟩ := a.polynomial
    exact ⟨2*X+4*p+4, fun n ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat,hp]⟩

theorem first (tag : Bool) (tail : Bits) (h : a.Emits x y) :
    (head tag a).Emits (frame x ++ tail) (FrameMachine.output tag y ++ tail) := by
  obtain ⟨p,hp⟩ := a.polynomial
  refine from_solver rfl ?_ (FrameMachine.head_spec tag tail (to_solver p hp h))
  intro n
  simp only [FrameMachine.headSolver,head,eval_add,eval_mul,eval_X,eval_ofNat,hp]

def tail (a : BitRoutine) : BitRoutine where
  code := FrameTail.code a.code
  fuel := fun n ↦ a.fuel n+2*n
  polynomial := by
    obtain ⟨p,hp⟩ := a.polynomial
    exact ⟨p+2*X, fun n ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat,hp]⟩

theorem second (pre : Bits) (h : a.Emits x y) :
    (tail a).Emits (frame pre ++ x) (frame pre ++ y) := by
  obtain ⟨p,hp⟩ := a.polynomial
  refine from_solver rfl ?_ (FrameTail.produces pre (to_solver p hp h))
  intro n
  simp only [FrameTail.lift,tail,eval_add,eval_mul,eval_X,eval_ofNat,hp]

def duplicate : BitRoutine :=
  ⟨DuplicateInput.code,fun n ↦ 8*n+5,⟨8*X+5,fun n ↦ by
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]⟩⟩

theorem dup (x : Bits) : duplicate.Emits x (frame x ++ x) := ⟨_,DuplicateInput.execution x⟩

def reverse : BitRoutine :=
  ⟨FrameReverse.code,fun n ↦ 4*n+3,⟨4*X+3,fun n ↦ by
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]⟩⟩

theorem rev (x : Bits) : reverse.Emits x x.reverse := ⟨_,FrameReverse.execution x⟩

theorem textbook (a : BitRoutine) (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (y : Bits),
    a.Emits (system A b) y → ∃ t,
    run a.code (system A b) (a.fuel (system A b).length) = some (y,t) ∧
    y.length < t ∧ t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q,hq⟩ := a.polynomial
  refine ⟨q.comp (5*X+C (2*d.size+2)),?_⟩
  intro m A b y h
  obtain ⟨t,ht,hl,hb⟩ := measured h
  refine ⟨t,ht,hl,hb.trans ?_⟩
  rw [← hq,eval_comp]
  apply evalMono
  simp only [eval_mul,eval_ofNat,eval_X,eval_add,eval_C]
  have := (size_bounds A b).2
  omega

end BitRoutine
end FlatnessBits
