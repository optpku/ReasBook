/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootReductions
/-! Average-case square roots to complete factorization with error ≤.001.
The subroutine is assumed efficient: otherwise its running time must remain
in a relative reduction bound, and no absolute polynomial-time conclusion
follows. The prime factorization is output explicitly, with repetitions. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.AverageSqrtFactoring
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.RootReductions
theorem factor_from_average_roots (A : RandomIntRAM.Program) (hA : AttemptPoly A)
    (hs : ∀ n : ℕ, 0<n → (1/1000:ℝ≥0∞) ≤ rootSuccess A n 2) :
    ∃ B : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ n : ℕ, 0<n →
        MonteCarloWithin B [(n:ℤ)] (CompleteFactorization n) (999/1000)
          (C*(bitLength (n:ℤ):ℝ≥0∞)^d) storeC storeD := by sorry

/-- The root subroutine of printed Exercise 12.15 takes just n and α. -/
def SquareRootAttemptPoly (A : RandomIntRAM.Program) : Prop :=
  ∃ C d storeC storeD : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ α : Powers n 2,
    ExpectedWithin A [(n : ℤ), (α.val.val.val : ℤ)] (AttemptOutput 2 α.val)
      ((C : ℝ≥0∞) * (bitLength (n : ℤ) : ℝ≥0∞) ^ d) storeC storeD

noncomputable def squareRootSuccess (A : RandomIntRAM.Program) (n : ℕ) : ℝ≥0∞ :=
  average (fun α : Powers n 2 => outcomeProbability A noOracles
    [(n : ℤ), (α.val.val.val : ℤ)] (RootOutput 2 α.val))

theorem factor_from_average_square_roots (A : RandomIntRAM.Program) (hA : SquareRootAttemptPoly A)
    (hs : ∀ n : ℕ, 0 < n → (1 / 1000 : ℝ≥0∞) ≤ squareRootSuccess A n) :
    ∃ B : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      MonteCarloWithin B [(n : ℤ)] (CompleteFactorization n) (999 / 1000)
        ((C : ℝ≥0∞) * (bitLength (n : ℤ) : ℝ≥0∞) ^ d) storeC storeD := by sorry

end ANTLocal.Ch12.AverageSqrtFactoring
