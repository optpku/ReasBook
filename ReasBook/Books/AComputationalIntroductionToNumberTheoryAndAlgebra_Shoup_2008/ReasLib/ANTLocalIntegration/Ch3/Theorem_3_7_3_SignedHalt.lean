/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedPair
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_Choice
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedInput
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO
open ANTLocal.RandomIntRAM (deterministicCode)

/-- Run a signed block from the serialized input and charge its final HALT.
The same constants bound all its intermediate registers and its time for
both signs, including zero and the one-bit inputs. -/
theorem signed_block_computes (block : Block) (exactSize : accurate block)
    (T : ℕ) (answer : ℤ → ℤ → ℤ)
    (execute : ∀ (P : Program) (pc B : ℕ) (a b : ℤ), Occurs P pc block →
      serialOffset (pairLength a b)+pairLength a b+1 ≤ B →
      ∃ z, BoundedPath P ⟨pc,inputMemory [a,b]⟩ ⟨pc+block.length,z⟩
        (T*(pairLength a b+1)) B ∧ outputMatches z [answer a b])
    (a b : ℤ) :
    ComputesWithin (deterministicCode (block.emit 0)) [a,b] [answer a b]
      (((4*T+1:ℕ):ℝ)*((bitLength a:ℝ)+bitLength b)) 17000 1 := by
  let P := deterministicCode (block.emit 0)
  let n := pairLength a b
  have located : Occurs P 0 block := by intro i; simp [P]
  have room : serialOffset n+n+1 ≤ 17000*(n+1) := by unfold serialOffset; omega
  obtain ⟨z,⟨fuel,hfuel,ran,safe⟩,result⟩ := execute P 0 (17000*(n+1)) a b located room
  have size : n=5+bitLength a+bitLength b := by
    simpa only [binaryDigits_length_eq_bitLength] using pair_length a b
  have ha : 1 ≤ bitLength a := le_max_left _ _
  have hb : 1 ≤ bitLength b := le_max_left _ _
  have wid : n+1 ≤ 4*(bitLength a+bitLength b) := by omega
  have better : fuel ≤ T*(4*(bitLength a+bitLength b)) :=
    hfuel.trans (Nat.mul_le_mul_left T wid)
  have clock : fuel+1 ≤ (4*T+1)*(bitLength a+bitLength b) := by
    rw [Nat.add_mul,Nat.one_mul]
    have eq : T*(4*(bitLength a+bitLength b))=4*T*(bitLength a+bitLength b) := by ring
    omega
  refine ⟨fuel+1,by exact_mod_cast clock,fuel,⟨0+block.length,z⟩,rfl,ran,?_,result,?_⟩
  · exact List.getD_eq_default _ _ (by simpa [P,exactSize 0] using le_refl block.length)
  · intro elapsed he state reached cell
    have bound := safe elapsed he state reached cell
    simp only [pow_one]
    exact bound.trans (Nat.mul_le_mul_left 17000 (by dsimp [n,pairLength]; omega))

end Ch3.SignedArithmetic
end
