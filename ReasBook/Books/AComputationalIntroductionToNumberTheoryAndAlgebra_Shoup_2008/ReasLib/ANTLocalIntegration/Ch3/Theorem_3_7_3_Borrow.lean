/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedOutput
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication ANT.Ch4.TwoSquaresMachine.SetupWords
open CRT.BitRAM

/-- Unsigned comparison from the actual borrow at the last column. The output
bank also already holds the exact nonnegative difference in the no-borrow case. -/
theorem borrow_run (P : Program) (pc a b d w x y B : ℕ) (m : Memory)
    (loc : Occurs P pc (combine true 210 211 222))
    (aa : 259 ≤ a) (bb : 259 ≤ b) (dd : 259 ≤ d)
    (A : m 210=(a:ℤ)) (R : m 211=(b:ℤ)) (D : m 222=(d:ℤ)) (W : m span=(w:ℤ))
    (ca : compatibleWords a d w) (cb : compatibleWords b d w)
    (left : NaturalWord m a w x) (right : NaturalWord m b w y)
    (safe : StoreBound B m) (ra : a+w ≤ B) (rb : b+w ≤ B) (rd : d+w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+17,z⟩ (3+15*w) B ∧
      z carry=(if x < y then 1 else 0) ∧
      (y ≤ x → NaturalWord z d w (x-y)) ∧
      (∀ i, 128 ≤ i → (i < d ∨ d+w ≤ i) → z i=m i) := by
  obtain ⟨ticks,z,_,bound,path,bit,bits,frame,_,_,safeAt,correct⟩ :=
    combine_run_with_last true P pc 210 211 222 a b d w m loc (by decide) (by decide)
      (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) A R D W ca cb left.binary right.binary
  rw [left.value,right.value] at correct
  change wordValue z d w-2^w*z carry=(x:ℤ)-y at correct
  have range := inverseWord_range bits
  have flag : z carry=if x < y then 1 else 0 := by
    by_cases xy : x < y
    · rw [if_pos xy]
      rcases bit with h|h
      · rw [h,mul_zero,sub_zero] at correct;omega
      · exact h
    · rw [if_neg xy]
      rcases bit with h|h
      · exact h
      · rw [h,mul_one] at correct;omega
  refine ⟨z,⟨ticks,bound,path,safeAt B safe ra rb rd⟩,flag,?_,?_⟩
  · intro yx
    apply NaturalWord.of_value bits
    simpa [flag,if_neg (by omega : ¬x < y),Int.natCast_sub yx] using correct
  · intro i hi apart
    apply frame i _ apart
    simp only [combineWorkRegister,lane,ptr,xDigit,yDigit,value,carry];omega
end Ch3.SignedArithmetic
