/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Remark 20.5.8: `O (1)` expected wait until a nontrivial split

Statement entry for the pipeline item labeled `Remark 20.5.8` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.4.2 "Equal degree factorization").

The source's quick-and-dirty analysis states that the expected number of main-loop attempts until
some nontrivial split is `O (1)`.

A nontrivial split is a main-loop attempt that replaces a partial factor `h` by
`{d, h/d}` with `d = gcd (rep (Mₖ (α)), h) ∉ {1, h}`; its per-attempt probability is at least
`1/2` in the regime of Theorem 20.7. The geometric wait `expectedSplitWait p` is the expected
number of main-loop attempts until such a split: the `n`-th attempt weight is
`(n + 1) (1 - p) ^ n p`, whose sum is `1 / p` for `0 < p ≤ 1`.

The literal `O (1)` is formalized as the constant bound `expectedSplitWait p ≤ 2` in the split
probability regime `1/2 ≤ p ≤ 1`, with no asymptotic machinery and no artificial input-size index;
the bound `1 / p` for general `0 < p` recovers the `O (1)` reading because `p` is a constant of
the algorithm.
-/

public section

namespace EdFComplexity

/-- The expected number of main-loop attempts of Algorithm EDF until the first nontrivial split,
for per-attempt nontrivial-split probability `p`: the geometric wait
`∑' n : ℕ, (n + 1) (1 - p) ^ n p`, whose value is `1 / p` for `0 < p ≤ 1`. -/
noncomputable def expectedSplitWait (p : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ) * (1 - p) ^ n * p

/-- Specification of `expectedSplitWait`: for `0 < p ≤ 1` the geometric wait is `1 / p`. -/
theorem expectedSplitWait_spec (p : ℝ) (hp : 0 < p) (hp_one : p ≤ 1) :
    expectedSplitWait p = 1 / p :=
  sorry

/-- Specification of `expectedSplitWait` with summability: for `0 < p ≤ 1` the attempt
weights `(n + 1) (1 - p) ^ n p` sum to `expectedSplitWait p`. -/
theorem expectedSplitWait_hasSum (p : ℝ) (hp : 0 < p) (hp_one : p ≤ 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * (1 - p) ^ n * p) (expectedSplitWait p) :=
  sorry

/-- General reciprocal bound: with per-attempt nontrivial-split probability `0 < p ≤ 1`, the
expected wait `expectedSplitWait p` until the first nontrivial split is at most `1 / p`. -/
theorem expectedSplitWait_le (p : ℝ) (hp : 0 < p) (hp_one : p ≤ 1) :
    expectedSplitWait p ≤ 1 / p :=
  sorry

/-- Remark 20.5.8 (1) (source idea: the expected number of main-loop attempts until some nontrivial
split is `O (1)`, constant-bound form): with per-attempt nontrivial-split probability
`1 / 2 ≤ p ≤ 1` — in particular at the source's initial-state value `p = 1/2` from
Theorem 20.7 — the expected wait `expectedSplitWait p` until the first nontrivial split is at most
the constant `2`, uniformly in the input. -/
theorem expectedSplitWait_le_two (p : ℝ) (hp_half : (1 : ℝ) / 2 ≤ p) (hp_one : p ≤ 1) :
    expectedSplitWait p ≤ 2 :=
  sorry

end EdFComplexity

end

@[expose] public section
open Polynomial ANTLocal.Ch20
namespace EdFComplexity
theorem actual_binary_edf_mean_wait {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (w k r : ℕ) (hw : 0 < w) (hk : 0 < k) (hr : 2 ≤ r)
    (hq : Fintype.card F = 2^w) (g : Fin r → F[X])
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i) ∧ (g i).natDegree = k)
    (hd : Function.Injective g) :
    let f := ∏ i, g i
    let failure := polynomialProbability F f.natDegree (fun a ↦
      let d := monicGCD ((binaryTracePolynomial w k).comp a) f
      d = 1 ∨ d = f)
    expectedSplitWait (1-(failure:ℝ)) ≤ 2 := by sorry
end EdFComplexity
