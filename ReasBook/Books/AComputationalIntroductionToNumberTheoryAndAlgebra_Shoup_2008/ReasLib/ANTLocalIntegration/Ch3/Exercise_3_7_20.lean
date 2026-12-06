/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Exercise 3 7 20: source-faithful executable data and precise contracts. -/

@[expose] public section

open ANTLocal.IntRAM

namespace ANT.Ch3

def greedySqrtStep (n i m : ℕ) : ℕ := if (m + 2 ^ i) ^ 2 ≤ n then m + 2 ^ i else m

def greedySqrt (n : ℕ) : ℕ :=
  let k := (bitLength n - 1) / 2
  ((List.range k).reverse).foldl (fun m i ↦ greedySqrtStep n i m) (2 ^ k)

/-- Part(a): the source's exact descending-bit greedy algorithm. -/
theorem greedySqrt_correct (n : ℕ) (hn : 0 < n) :
    greedySqrt n = Nat.sqrt n ∧ (greedySqrt n) ^ 2 ≤ n ∧ n < (greedySqrt n + 1) ^ 2 := by sorry

/-- For the improved implementation retain m²; no fresh multiplication m*m
is needed in a loop iteration. -/
def sqrtCachedStep (n i m square : ℕ) : ℕ × ℕ :=
  let candidateSquare := square + 2 ^ (i + 1) * m + 2 ^ (2 * i)
  if candidateSquare ≤ n then (m + 2 ^ i, candidateSquare) else (m, square)

theorem sqrtCachedStep_invariant (n i m : ℕ) :
    (sqrtCachedStep n i m (m ^ 2)).1 = greedySqrtStep n i m ∧
    (sqrtCachedStep n i m (m ^ 2)).2 = ((sqrtCachedStep n i m (m ^ 2)).1) ^ 2 := by sorry

/-- One actual RAM cached update costs O(ell) on the invariant data. -/
theorem sqrt_cached_iteration_linear :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ n i m ell : ℕ, 0 < ell → bitLength n ≤ ell → m ^ 2 ≤ n → i ≤ ell →
        ComputesWithin program [(n : ℤ), (i : ℤ), (m : ℤ), (m ^ 2 : ℕ)]
          [((sqrtCachedStep n i m (m ^ 2)).1 : ℤ), ((sqrtCachedStep n i m (m ^ 2)).2 : ℤ)]
          (K * (ell : ℝ)) C d := by sorry

/-- Part(b): naive cubic and cached quadratic full implementations. The two
RAM programs produce the actual greedy algorithm's output. -/
theorem greedySqrt_running_times :
    ∃ naive cached : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ n : ℕ, 0 < n →
        ComputesWithin naive [(n : ℤ)] [(greedySqrt n : ℤ)]
          (K * (bitLength n : ℝ) ^ 3) C d ∧
        ComputesWithin cached [(n : ℤ)] [(greedySqrt n : ℤ)]
          (K * (bitLength n : ℝ) ^ 2) C d := by sorry

end ANT.Ch3

end
