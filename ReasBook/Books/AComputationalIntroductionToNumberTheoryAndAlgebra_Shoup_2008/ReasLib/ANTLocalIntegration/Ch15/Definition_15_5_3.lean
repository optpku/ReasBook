/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Algorithm_15_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_5_1
/-! The quadratic-sieve setup in the long source item. Shared definitions
above contain the polynomial, good values and actual stride-sieving loop.
The source's density approximation is named as an unproved hypothesis, not
an unconditional theorem. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.QuadraticSieveSetup
open ANTLocal.QuadraticSieve ANTLocal.SmoothRelations
def quadraticPolynomial (n : ℕ) : Polynomial ℤ := F n
def DensityHeuristic (Y Z : ℕ → ℕ) : Prop := RelationDensityHeuristic Y Z
theorem value_bounds (n z s : ℕ) (hn : 1<n) (hs : 1≤s) (hsz : s≤z) :
    1≤value n s ∧ (value n s:ℝ) ≤ (z:ℝ)^2+2*z*Real.sqrt n := by sorry
theorem values_near_square_root (Z : ℕ → ℕ)
    (hZ : ANTLocal.SEDL.SubexponentialParameter Z (1/2)) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ s : ℕ, 1≤s → s≤Z n →
      (value n s:ℝ) ≤ Real.rpow n (1/2+ε) := by sorry
end ANTLocal.Ch15.QuadraticSieveSetup
