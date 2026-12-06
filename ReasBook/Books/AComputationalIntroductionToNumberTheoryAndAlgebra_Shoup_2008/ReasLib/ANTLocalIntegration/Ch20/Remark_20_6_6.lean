/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_2

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_9_SplitCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_6_SplitCardinality

/-!
# Remark 20.6.6

In Stage 2 (splitting with a basis for `B`) of Berlekamp's algorithm (Algorithm B2), the loop
finishes after getting `r - 1` non-trivial splits, where `r := ℓ / k` is the number of distinct
monic irreducible factors of `f`. The same sentence occurs in the quick-and-dirty analysis of
Algorithm EDF. The partial factorization `H` starts as `{f}` with `|H| = 1`, the loop runs while
`|H| < r`, and each nontrivial split replaces one block by two blocks, so a stopped `H` reached
from the initial set by those `r - 1` nontrivial splits has `|H| = r = (r - 1) + 1` blocks.

The split counter lives in `Ch20/Remark_20_5_9_SplitCount.lean`; the split-reachability relation
`splitIncrementCount` and its cardinality invariant live in
`Ch20/Remark_20_6_6_SplitCardinality.lean`.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F] {f : F[X]} {ℓ k : ℕ}

/-- Remark 20.6.6: in Stage 2 of Algorithm B2 the partial factorization starts as `H₀ = {f}`
with `|H₀| = 1`, the loop stops at the source's threshold `|H| = r` (`Stopped H I.r`), and each of
the `r - 1` nontrivial splits replaces one block by two. Hence a terminal factor set reached from
`{f}` by `splitStepCount I.r` nontrivial splits has exactly `r` blocks, i.e.
`|H| = splitStepCount I.r + 1`, where `r := ℓ / k` is the number of distinct monic irreducible
factors of `f`. The reachability-by-splits hypothesis `hreach` is the loop semantics of the
algorithm; the stopping condition alone does not express it. -/
theorem b2_finishes_after_nontrivialSplits (I : EDFInput F f ℓ k) {H : Finset F[X]}
    (hr : 1 ≤ I.r)
    (hreach : splitIncrementCount (initialCarrier f) H (splitStepCount I.r))
    (hstop : Stopped H I.r) :
    H.card = splitStepCount I.r + 1 :=
  sorry

/-- Count form of the same remark: the algorithm finishes after performing exactly `r - 1`
nontrivial splits, where `r := ℓ / k` is the number of distinct monic irreducible factors of `f`.
The performed split number `m` is tied to the terminal factor set `H` by
`splitIncrementCount (initialCarrier f) H m`, and `hr` is the positivity `1 ≤ r`. -/
theorem b2_nontrivialSplitCount_eq (I : EDFInput F f ℓ k) {H : Finset F[X]} {m : ℕ}
    (hr : 1 ≤ I.r)
    (hm : splitIncrementCount (initialCarrier f) H m)
    (hstop : Stopped H I.r) :
    m = I.r - 1 :=
  sorry

end EdFComplexity

end

@[expose] public section
open Polynomial
namespace ANTLocal.Ch20.Berlekamp
theorem b2_count_successful_splits {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (hf : f.Monic) (hs : Squarefree f)
    (hp : 0 < f.natDegree) (hb : ValidBasis f g) (draws : ℕ → Fin r → F) (n : ℕ) :
    (∑ t ∈ Finset.range n, (b2Trace f g draws (t+1)).card - (b2Trace f g draws t).card) =
      (b2Trace f g draws n).card - 1 ∧
    ((b2Trace f g draws n).card = r →
      (∑ t ∈ Finset.range n, (b2Trace f g draws (t+1)).card - (b2Trace f g draws t).card) =
        r - 1) := by sorry
end ANTLocal.Ch20.Berlekamp
