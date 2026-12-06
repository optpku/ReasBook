/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_3_MonteCarlo

/-!
# Definition 9.2.9: strict polynomial time

The source says that an algorithm `A` runs in strict polynomial time if there are constants
`a`, `b`, and `c` such that for every `n` and every input `x` of size `n`, the running time of
`A` on input `x` is strictly bounded by `a * n ^ b + c` (as in Example 9.2.2). Following
Example 9.2.2, "strictly bounded" means the run halts, so encoding the bound as a `ℕ`-valued step
count `A.time x ω ≤ a * size x ^ b + c` on every execution `ω` is faithful to the source. The
parenthetical reference is to that example's halting sense, not an identification with the
driven-execution predicate `ProbabilisticAlgorithm.StrictlyBounded`, which lives on a different
machine model.

The canonical owner of this notion in the repository is
`ProbabilisticAlgorithm.Algorithm.RunsInStrictPolynomialTime`, which bounds the running-time
random variable `A.time x ω` at every execution `ω` of every input `x` by `a * size x ^ b + c`.
The labelled entry below is the check-only identification of that owner. The companion
statements expose its defining content and the bridge to the per-size reading of the source,
where the size of `x` is carried by an explicit size function `size : X → ℕ`.
-/

open ProbabilisticAlgorithm

@[expose] public section

universe u v

/-
Definition 9.2.9: an algorithm `A` runs in strict polynomial time (with respect to the
input-size function `size`) exactly when it satisfies the canonical predicate
`Algorithm.RunsInStrictPolynomialTime`, i.e. there are `a b c : ℕ` with
`A.time x ω ≤ a * (size x) ^ b + c` for every input `x` and every execution `ω : A.Ω x`.
-/
#check @Algorithm.RunsInStrictPolynomialTime

namespace Algorithm

/-- Definition 9.2.9 (1): definition unfolding: strict polynomial time is the explicit existence
of natural constants `a`, `b`, `c` bounding `A.time x ω` for every input `x` and execution `ω`. -/
theorem runsInStrictPolynomialTime_iff {X : Type u} (A : Algorithm X) (size : X → ℕ) :
    A.RunsInStrictPolynomialTime size ↔
      ∃ a b c : ℕ, ∀ x : X, ∀ ω : A.Ω x, A.time x ω ≤ a * size x ^ b + c :=
  sorry

/-- Definition 9.2.9 (2): the source's per-size reading, where on every input `x` of size
`n = size x` every execution halts within `a * n ^ b + c` steps. -/
theorem runsInStrictPolynomialTime_iff_forall_size {X : Type u} (A : Algorithm X)
    (size : X → ℕ) :
    A.RunsInStrictPolynomialTime size ↔
      ∃ a b c : ℕ, ∀ n : ℕ, ∀ x : X, size x = n →
        ∀ ω : A.Ω x, A.time x ω ≤ a * n ^ b + c :=
  sorry

/-- Definition 9.2.9 (3): witness elimination: the constants `a`, `b`, `c` of strict polynomial
time bound the running time of every execution of every input by `a * size x ^ b + c`. -/
theorem exists_bounds_of_runsInStrictPolynomialTime {X : Type u} (A : Algorithm X)
    (size : X → ℕ) (h : A.RunsInStrictPolynomialTime size) :
    ∃ a b c : ℕ, ∀ x : X, ∀ ω : A.Ω x, A.time x ω ≤ a * size x ^ b + c :=
  sorry

end Algorithm

end


@[expose] public section
namespace ANTLocal.RandomIntRAM

/-- Strict polynomial time bounds every actual fair-bit execution by requiring
all states reachable after the bound to have completed. A finite path has
positive mass, so this includes every finite random choice. -/
def SourceStrictPolynomialTime (program : Program) : Prop :=
  NoOracle program ∧ ∃ a b c : ℕ, ∀ input : List ℤ, ∀ s,
    s ∈ (run program noOracles input (a * (IntRAM.serialize input).length ^ b + c)).support →
      s.status = .done

end ANTLocal.RandomIntRAM
