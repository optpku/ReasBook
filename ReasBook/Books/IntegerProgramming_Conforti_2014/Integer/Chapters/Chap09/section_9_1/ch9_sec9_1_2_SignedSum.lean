/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedOutput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionExpr

/-! A complete two-stack path from a pair of internal words to a signed,
self-delimiting result. The width convention is part of the input format.
No intermediate word, carry or sign is passed by the host. -/
namespace FlatnessBits.SignedSum
open Binary Polynomial

def width (x y : ℤ) := max (EncodingSize.integer x) (EncodingSize.integer y) + 1

def input (x y : ℤ) : Bits :=
  frame (word (width x y) x) ++ word (width x y) y

theorem frame_size (xs : Bits) : (frame xs).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [frame,List.length_cons,ih]
    omega

theorem input_size (x y : ℤ) : (input x y).length = 3*width x y+1 := by
  simp only [input,List.length_append,frame_size,word_length]
  omega

noncomputable def adder : Solver := ⟨FrameAdder.code,3*X*X+4*X+2⟩

theorem first (x y : ℤ) : adder.Produces (input x y) (word (width x y) (x+y)) := by
  have h := FrameAdder.add_word (width x y) x y
  rw [FrameAdder.add,word_length] at h
  refine ⟨_,run_mono h ?_⟩
  have hw : width x y ≤ (input x y).length := by rw [input_size]; omega
  apply le_trans _ (evalMono adder.bound hw)
  simp only [adder,FrameAdder.budget,eval_add,eval_mul,eval_ofNat,eval_X,le_refl]

def code := ProgramChain.chain FrameAdder.code SignedOutput.code
noncomputable def solver := ProgramChain.compose adder SignedOutput.solver

theorem produces (x y : ℤ) : solver.Produces (input x y) (integer (x+y)) :=
  ProgramChain.produces (first x y)
    (SignedOutput.produces _ _ (FractionExpr.integer_add_max x y))

def fuel (n : ℕ) :=
  let a := FrameAdder.budget n
  SignedOutput.fuel a + ProgramChain.allowance n a + 1

theorem fuel_eq (n : ℕ) : solver.bound.eval n = fuel n := by
  change (ProgramChain.budget adder.bound SignedOutput.bound).eval n = _
  rw [ProgramChain.budget_eval,SignedOutput.bound_eval]
  simp only [adder,fuel,FrameAdder.budget,eval_add,eval_mul,eval_ofNat,eval_X]

theorem measured (x y : ℤ) : ∃ t,
    run code (input x y) (fuel (input x y).length) = some (integer (x+y),t) ∧
    (integer (x+y)).length < t ∧ t ≤ fuel (input x y).length := by
  rw [← fuel_eq]
  exact Solver.measured (produces x y)

theorem textbook : ∃ p : Polynomial ℕ, ∀ x y : ℤ, ∃ t,
    run code (input x y) (fuel (input x y).length) = some (integer (x+y),t) ∧
    t ≤ p.eval (EncodingSize.integer x + EncodingSize.integer y) := by
  refine ⟨solver.bound.comp (3*(X+1)+1),?_⟩
  intro x y
  obtain ⟨t,ht,_,hb⟩ := measured x y
  refine ⟨t,ht,hb.trans ?_⟩
  rw [← fuel_eq,eval_comp]
  apply evalMono
  simp only [input_size,width,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
  omega

end FlatnessBits.SignedSum
