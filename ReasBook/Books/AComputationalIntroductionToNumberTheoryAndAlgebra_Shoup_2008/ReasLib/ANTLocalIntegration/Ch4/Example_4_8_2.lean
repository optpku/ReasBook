/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Example_4_8_1

/-! # Example 4 8 2: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def largest71PrimesUnder65536 : List ℕ :=
  ((List.range 65536).filter (fun n ↦ decide (Nat.Prime n))).reverse.take 71

theorem message_blocks_1024_bit_example :
    largest71PrimesUnder65536.length = 71 ∧
    largest71PrimesUnder65536.getLastD 0 = 64717 ∧
    (∀ p ∈ largest71PrimesUnder65536, Nat.Prime p ∧ 2 ^ 15 ≤ p ∧ p < 2 ^ 16) ∧
    (2 : ℕ) ^ 1121 < largest71PrimesUnder65536.prod ∧
    2 * (2 : ℕ) ^ 1024 * ((2 : ℕ) ^ 48) ^ 2 < largest71PrimesUnder65536.prod ∧
    71 * 16 = 1136 ∧ 1136 - 1024 = 112 ∧
    (112 : ℚ) / 1024 = 7 / 64 := by sorry

def messageExampleModuli (i : Fin 71) : ℕ := largest71PrimesUnder65536.getD i.val 1

theorem messageExample_numeric_margins :
    (2 : ℝ) ^ ((1598 : ℝ) / 100) < 64717 ∧
    (2 : ℝ) ^ ((113458 : ℝ) / 100) < largest71PrimesUnder65536.prod ∧
    (∀ S : Finset (Fin 71), S.card ≤ 3 → (∏ i ∈ S, messageExampleModuli i) ≤ 2 ^ 48) := by sorry

theorem messageExample_corrects_three_errors (received : Fin 71 → ℕ) (a : ℕ)
    (ha : a < 2 ^ 1024) (herr : corruptions messageExampleModuli received a ≤ 3) :
    boundedCRTDecoder messageExampleModuli (2 ^ 1024) 3 received = some a := by sorry


/-- The concrete block code uses the same effective CRT/EEA decoder. -/
theorem messageExample_sourceDecoder_corrects_three_errors (received : Fin 71 → ℕ) (a : ℕ)
    (ha : a < 2 ^ 1024) (herr : corruptions messageExampleModuli received a ≤ 3) :
    sourceCRTDecode messageExampleModuli received (2 ^ 1024) (2 ^ 48) = some (a : ℤ) := by
  sorry

end ANT.Ch4

end
