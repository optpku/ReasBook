/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PairWidth

/-! A single finite program from two ordinary, self-delimiting integer
encodings to the self-delimiting encoding of their sum. There is no
caller-supplied width, extension, boundary marker or carry. -/
namespace FlatnessBits.IntegerAddition
open Binary Polynomial
open PairPadding (input width padded)

noncomputable def reader : Solver := ⟨WordReader.code,3*X+4⟩

theorem read (w : ℕ) (z : ℤ) (h : z.natAbs.size ≤ w) :
    reader.Produces (WordReader.input w z) (word w z) := by
  refine ⟨_,run_mono (WordReader.exact_execution w z h) ?_⟩
  simp only [reader,WordReader.budget,eval_add,eval_mul,eval_X,eval_ofNat,
    WordReader.input,List.length_append,List.length_replicate,integer,List.length_cons,
    natural_length]
  omega

noncomputable def readers := FramePair.pair true reader reader

def readCode := ProgramChain.chain (FrameTail.code WordReader.code)
  (FrameMachine.code false true WordReader.code)

def words (x y : ℤ) := frame (word (width x y) x) ++ word (width x y) y

theorem load (x y : ℤ) : readers.Produces (padded x y) (words x y) :=
  FramePair.produces true (read (width x y) x (by unfold width; omega))
    (read (width x y) y (by unfold width; omega))

theorem sum (x y : ℤ) : SignedSum.solver.Produces (words x y) (integer (x+y)) := by
  have h := FrameAdder.add_word (width x y) x y
  rw [FrameAdder.add,word_length] at h
  have ha : SignedSum.adder.Produces (words x y) (word (width x y) (x+y)) := by
    refine ⟨_,run_mono h ?_⟩
    have hw : width x y ≤ (words x y).length := by
      rw [words,List.length_append,word_length]; omega
    apply le_trans _ (evalMono SignedSum.adder.bound hw)
    simp only [SignedSum.adder,FrameAdder.budget,eval_add,eval_mul,eval_ofNat,eval_X,le_refl]
  have hs := FractionExpr.integer_add_max x y
  rw [EncodingSize.integer_eq x,EncodingSize.integer_eq y] at hs
  exact ProgramChain.produces ha (SignedOutput.produces _ _ (by unfold width; omega))

noncomputable def solver :=
  ProgramChain.compose PairPadding.solver (ProgramChain.compose readers SignedSum.solver)

def code := ProgramChain.chain PairPadding.code (ProgramChain.chain readCode SignedSum.code)

theorem produces (x y : ℤ) : solver.Produces (integer x ++ integer y) (integer (x+y)) :=
  ProgramChain.produces (PairPadding.produces x y) (ProgramChain.produces (load x y) (sum x y))

def readFuel (n : ℕ) :=
  let a := 3*n+4+2*n
  (2*a+4*(3*a+4)+4) + ProgramChain.allowance n a + 1

theorem read_eval (n : ℕ) : readers.bound.eval n = readFuel n := by
  change (ProgramChain.budget (FrameTail.lift reader).bound
    (FrameMachine.headSolver true reader).bound).eval n = _
  rw [ProgramChain.budget_eval]
  simp only [FrameTail.lift,reader,FrameMachine.headSolver,
    eval_add,eval_mul,eval_X,eval_ofNat,readFuel]

def fuel (n : ℕ) :=
  let a := 7*n
  SignedSum.fuel (readFuel a) + ProgramChain.allowance a (readFuel a) + 1 +
    ProgramChain.allowance n a + 1

theorem fuel_eq (n : ℕ) : solver.bound.eval n = fuel n := by
  change (ProgramChain.budget PairPadding.solver.bound
    (ProgramChain.budget readers.bound SignedSum.solver.bound)).eval n = _
  rw [ProgramChain.budget_eval,ProgramChain.budget_eval,SignedSum.fuel_eq,read_eval]
  simp only [fuel,PairPadding.solver,eval_mul,eval_ofNat,eval_X]

theorem code_eq : solver.code = code := by
  dsimp only [solver,code,ProgramChain.compose,PairPadding.solver,readers,FramePair.pair,
    reader,FrameTail.lift,FrameMachine.headSolver,readCode,SignedSum.solver,SignedSum.adder,
    SignedOutput.solver,SignedSum.code]

theorem measured (x y : ℤ) : ∃ t,
    run code (input x y) (fuel (input x y).length) = some (integer (x+y),t) ∧
    (integer (x+y)).length < t ∧ t ≤ fuel (input x y).length := by
  rw [← fuel_eq,← code_eq]
  exact Solver.measured (produces x y)

theorem textbook : ∃ p : Polynomial ℕ, ∀ x y : ℤ, ∃ t,
    run code (integer x ++ integer y) (fuel (integer x ++ integer y).length) =
      some (integer (x+y),t) ∧ t ≤ p.eval (EncodingSize.integer x + EncodingSize.integer y) := by
  refine ⟨solver.bound.comp (2*X),?_⟩
  intro x y
  obtain ⟨t,ht,_,hb⟩ := measured x y
  refine ⟨t,ht,hb.trans ?_⟩
  rw [← fuel_eq,eval_comp]
  apply evalMono
  simp only [input,List.length_append,integer,List.length_cons,natural_length,eval_mul,
    eval_X,eval_ofNat,EncodingSize.integer_eq]
  omega

end FlatnessBits.IntegerAddition
