/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedPair
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_Choice
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO
open ANTLocal.RandomIntRAM (deterministicCode)

/-- Close a product-time two-input tape, charging HALT and certifying the
same uniform store bound for every input, including a zero signed operand. -/
theorem product_time_computes (block : Block) (exactSize : accurate block)
    (T : ℕ) (a b : ℤ) (output : List ℤ) (left right : ℕ)
    (left_pos : 0<left) (right_pos : 0<right)
    (execute : ∀ (P : Program) (pc B : ℕ), Occurs P pc block →
      serialOffset (pairLength a b)+pairLength a b+1 ≤ B →
      ∃ z, BoundedPath P ⟨pc,inputMemory [a,b]⟩ ⟨pc+block.length,z⟩
        (T*(left*right)) B ∧ outputMatches z output) :
    ComputesWithin (deterministicCode (block.emit 0)) [a,b] output
      (((T+1:ℕ):ℝ)*left*right) 17000 1 := by
  let P := deterministicCode (block.emit 0)
  let n := pairLength a b
  have located : Occurs P 0 block := by intro i; simp [P]
  have room : serialOffset n+n+1 ≤ 17000*(n+1) := by unfold serialOffset; omega
  obtain ⟨z,⟨fuel,hfuel,ran,safe⟩,result⟩ := execute P 0 (17000*(n+1)) located room
  have hprod : 1 ≤ left*right := Nat.mul_pos left_pos right_pos
  have clock : fuel+1 ≤ (T+1)*left*right := by
    rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add hfuel hprod
  refine ⟨fuel+1,by exact_mod_cast clock,fuel,⟨0+block.length,z⟩,rfl,ran,?_,result,?_⟩
  · apply List.getD_eq_default
    simp [P,exactSize 0]
  · intro elapsed he state reached cell
    have bound := safe elapsed he state reached cell
    simp only [pow_one]
    exact bound.trans (Nat.mul_le_mul_left 17000 (by dsimp [n,pairLength]; omega))

end Ch3.SignedArithmetic
end
