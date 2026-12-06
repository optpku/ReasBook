/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_4_1_IndexSet

/-!
# Notation 2.4.1: the index sets `I_m = {0, …, m − 1}`

The source fixes the following notation. For each positive integer `m`, the symbol `I_m` denotes
the set `{0, …, m − 1}`; this set is later used as the index set of a congruence system
(`I_n ≃ I_{n₁} × ⋯ × I_{n_k}`) and as a range of residues.

The canonical owner of this vocabulary is `Finset.range`, which is exposed as the reusable
declaration `I` in `Ch2.Notation_2_4_1_IndexSet` together with its membership, `Ico`, cardinality,
and nonemptiness API. This target file records the labeled source-facing entry as the reuse check:
`I_m` is exactly `Finset.range m`, the mathlib name for `{0, …, m − 1}`.
-/

public section

/-- Notation 2.4.1: for each positive integer `m`, the symbol `I_m` denotes the set
`{0, …, m − 1}`. The canonical mathlib owner is `Finset.range m`, whose elements are exactly the
natural numbers below `m`; the item's reusable spelling `I` and its companion API live in
`Ch2.Notation_2_4_1_IndexSet`. -/
def I_m (m : ℕ) : Finset ℕ :=
  Finset.range m

end

-- Canonical mathlib and item-owned owners underlying Notation 2.4.1: the range `{0, …, m − 1}`
-- and the companion API exposing that `I_m` is exactly this range.
#check Finset.range
#check Finset.mem_range
#check Finset.range_eq_Ico
#check Finset.card_range
#check Nat.Iio_eq_range
#check I
#check mem_I
#check I_eq_Ico
#check card_I
#check I_nonempty
