/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Exercise 3 9 9: source §3.5.
Programs, actual executions, binary I/O and all intermediate-size bounds are
explicit in the shared deterministic RAM model. Proof stage may remain sorry. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM

namespace ANT.Ch3

/-- Source floating-point pair (a,e): a is stored in binary and e is a
word-sized exponent, as appropriate to the RAM index/length model. -/
def IsKBitApprox (k : ℕ) (z : ℝ) (a e : ℤ) : Prop :=
  bitLength a = k ∧ ∃ epsilon : ℝ, |epsilon| ≤ (2 : ℝ) ^ (-(k : ℤ) + 1) ∧
    (a : ℝ) * (2 : ℝ) ^ e = (1 + epsilon) * z

/-- Newton's exact update for f(x)=x⁻¹-b is x(2-bx). Its relative error
has a MINUS sign; the old helper's positive-square identity was incorrect. -/
def newtonReciprocal (b x : ℝ) : ℝ := x * (2 - b * x)

theorem reciprocal_newton_error (b epsilon : ℝ) (hb : b ≠ 0) :
    b * (newtonReciprocal b ((1 + epsilon) / b) - 1 / b) = -epsilon ^ 2 := by
  sorry

/-- The source's reciprocal algorithm in O(M(k)); input b may have many more
than k bits. Only the exponent is emitted as a RAM word; the mantissa is an
actual k-bit vector, so no complete reciprocal is hidden in a memory cell. -/
theorem reciprocal_approximation_time (M : ℕ → ℝ) (hM : WellBehaved M)
    (hMul : MultiplicationTimeBound M) :
    ∃ program : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧ T =O[Filter.atTop] M ∧
      ∀ b k : ℕ, 0 < b → 0 < k → ∃ a e : ℤ,
        IsKBitApprox k (1 / (b : ℝ)) a e ∧
        ComputesRawWithin program (serialize [(b : ℤ), (k : ℤ)])
          (serialize [a] ++ [e]) (T k) C d := by sorry


/-- A fixed number of high bits per precision bit suffices for Newton refinement.
The full length of b is available in the input header. -/
theorem reciprocal_newton_refinement (M : ℕ → ℝ) (hM : WellBehaved M)
    (hMul : MultiplicationTimeBound M) :
    ∃ program : Program, ∃ A K : ℝ, ∃ C d : ℕ, 0 < A ∧ 0 < K ∧ 0 < C ∧
      ∀ (b t : ℕ) (a e : ℤ), 0 < b → 3 ≤ t →
        IsKBitApprox t (1 / (b : ℝ)) a e →
        let h := min b.size (Nat.ceil (A * t))
        let leading := b / 2 ^ (b.size - h)
        ∃ a' e' : ℤ, IsKBitApprox (2 * t - 2) (1 / (b : ℝ)) a' e' ∧
          ComputesRawWithin program
            (serialize [(leading : ℤ), (t : ℤ), a] ++ [(b.size : ℤ), e])
            (serialize [a'] ++ [e']) (K * M t) C d := by
  sorry

end ANT.Ch3

end
