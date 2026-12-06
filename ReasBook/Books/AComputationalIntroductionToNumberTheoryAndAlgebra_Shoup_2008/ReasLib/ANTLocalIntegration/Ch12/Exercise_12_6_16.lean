/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootReductions
/-! Average-to-worst-case m-th roots by uniform multiplicative blinding.
The output is failure or a verified root; the actual average success
probability is rootSuccess, rather than a separately assumed cost or answer. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.RootAmplification
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.RootReductions
theorem amplify_roots (A : RandomIntRAM.Program) (hA : AttemptPoly A) :
    ∃ B : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ n m : ℕ, 0<n → 0<m → ∀ α : Powers n m,
        ExpectedWithin B [(n:ℤ),(m:ℤ),(α.val.val.val:ℤ)] (AttemptOutput m α.val)
          (C*((bitLength (n:ℤ)+bitLength (m:ℤ)):ℝ≥0∞)^d) storeC storeD ∧
        ((1/1000:ℝ≥0∞) ≤ rootSuccess A n m →
          (999/1000:ℝ≥0∞) ≤ outcomeProbability B noOracles
            [(n:ℤ),(m:ℤ),(α.val.val.val:ℤ)] (RootOutput m α.val)) := by sorry
end ANTLocal.Ch12.RootAmplification
