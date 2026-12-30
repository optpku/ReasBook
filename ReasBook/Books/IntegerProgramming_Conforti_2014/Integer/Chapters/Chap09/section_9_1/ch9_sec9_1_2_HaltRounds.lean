/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltSweep

namespace FlatnessBits.HaltRounds
open Conforti96 MatrixWrite
open SwapStop (Stops rank)
variable {n : ℕ} (B : RationalBasis n)

def step (xs : Bits) : Option (Bits × Bool × ℕ) := do
  let (U,[],r) ← decode n xs | none
  let (V,t) ← HaltSweep.run B U n
  let (ys,b,u) ← HaltProject.run B V
  return (ys,b,r+t+u)


theorem step_eq : @step n = @SwapLoop.step n := by
  funext A xs
  simp only [step,SwapLoop.step,HaltSweep.run_eq,HaltProject.run_eq]
  cases MatrixWrite.decode n xs with
  | none => rfl
  | some z => obtain ⟨v,r,t⟩ := z; cases r <;> rfl

def follow (A : RationalBasis n) (xs : Bits) (h : Stops A xs) (a c : ℕ) :
    Bits × ℕ × ℕ :=
  match he : step A xs with
  | none => (SwapStop.valid h (by rw [← step_eq];exact he)).elim
  | some (z,false,v) => (z,a,c+v)
  | some (z,true,v) =>
    follow A z (SwapStop.tail h (by rw [← step_eq];exact he)) (a+1) (c+v)
termination_by rank h
decreasing_by exact SwapStop.drops h (by rw [← step_eq];exact he)

theorem follow_eq (xs : Bits) (h : Stops B xs) (a c : ℕ) :
    follow B xs h a c = SwapStop.follow B xs h a c := by
  rw [follow,SwapStop.follow]
  split
  · rename_i he
    rw [step_eq] at he
    exact (SwapStop.valid h he).elim
  · rename_i z v he
    rw [step_eq] at he
    split <;> rename_i e <;> rw [he] at e <;> cases e
    rfl
  · rename_i z v he
    rw [step_eq] at he
    split <;> rename_i e <;> rw [he] at e <;> cases e
    exact follow_eq z (SwapStop.tail h he) (a+1) (c+v)
termination_by rank h
decreasing_by exact SwapStop.drops h (by assumption)

def run :=
  let a := emit (1 : Change n)
  follow B a.1 (SwapStop.initial B) 0 a.2

theorem run_eq : @run n = @SwapStop.run n := by
  funext A
  exact follow_eq _ _ _ _ _
end FlatnessBits.HaltRounds

namespace FlatnessBits.HaltRounds
open Conforti96 MatrixWrite PrintedRun RestoreSize Polynomial
theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d),
    ∃ V s t, ∃ hv : IsUnit (Matrix.det (V : Change d)),
      run A = (enc V,s,t) ∧ (enc V).length < t ∧ s < limit A ∧
      t ≤ p.eval A.encodingSize ∧
      basis_reduction_condition_i (A.basisAfterUnimodular V hv) ∧
      Stable (A.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        matrix_generated_lattice (A.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (A.basisAfterUnimodular V hv)) := by
  simpa only [run_eq] using SwapStop.certified
end FlatnessBits.HaltRounds
