/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_11_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_11_1

/-!
# Remark 8.11.3: Boole's inequality and equality for countably infinite families

The source observes that the statements and theorems of §8.1 carry over verbatim to countably
infinite sample spaces, and then states explicitly that Boole's inequality (8.6) and Boole's
equality (8.7) remain valid for countably infinite families of events. For a discrete probability
distribution `p : PMF Ω`, an infinite sequence of events `A i`, and the union
`Aunion = ⋃ i, A i`:

- `P[Aunion] ≤ ∑ i, P[A i]`, with no measurability hypothesis, and
- `P[Aunion] = ∑ i, P[A i]` when the events are pairwise disjoint, without a measurability
  hypothesis.

The `i ≥ 1` indexing of the source is reindexed by `ℕ` in the reusable owner
`Ch8.Theorem_8_11_1`. The main labeled entry records canonical reuse of the two
`Ch8.Theorem_8_11_1` declarations via this `ℕ` reindexing.
-/

public section

universe u

open scoped ENNReal

namespace Ch8

-- Remark 8.11.3. For a countably infinite sample space the statements of §8.1 carry over; in
-- particular Boole's inequality and Boole's equality hold for countably infinite families of
-- events. Both clauses are owned by `Ch8.Theorem_8_11_1` for a sequence `𝒜 : ℕ → Set Ω`: Boole's
-- inequality does not need measurability, and Boole's equality needs pairwise disjointness.
#check @Ch8.eventProbability_iUnion_le
#check @Ch8.eventProbability_iUnion_eq_tsum_of_pairwiseDisjoint

end Ch8

end
