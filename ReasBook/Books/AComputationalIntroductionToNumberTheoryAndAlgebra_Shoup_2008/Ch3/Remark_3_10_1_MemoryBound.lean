/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# Bounding the bit lengths of numbers stored in RAM memory cells

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 89.






The one reusable notion the passage needs is exactly that realism constraint: the *sizes* of the
numbers held in the machine's cells are bounded. The chapter already owns the source's length
function `len` as `Int.bitLength` (see `Ch3.Remark_3_7_9_Representation`: `len a = max 1 (Nat.size
a.natAbs)`, the number of bits of `|a|`), so a memory state `s : ℕ → ℤ` — the chapter's RAM stores
`memory : ℕ → ℤ` (see `Machine.RAM`) — has *bounded cell length* when every cell content has bit
length at most `bound`.

This module is the reusable foundation: the `Prop`-valued predicate `Ch3.IsBoundedCellLength`, its
defining unfolding, its monotonicity in the bound, its concrete zero-bound case, and the equivalent
content-range reading over mathlib's `Nat.size_le`. The choice of `bound` is a modelling decision,
so it is an explicit parameter (never a global instance), matching the chapter's treatment of
`Ch3.IsPolynomialTime` and `Ch3.IsClassicalBound`. Later realism statements of the chapter can take
`(h : Ch3.IsBoundedCellLength bound s)` as an explicit hypothesis.
-/

public section

namespace Ch3

/-- Remark 3.10.1 (memory bound): the source's realism constraint "restricting the sizes of numbers
stored in the memory cells", read through the chapter's length function `len = Int.bitLength`. A
memory state `s : ℕ → ℤ` has *bounded cell length* with bound `bound` when every cell content has
bit length at most `bound`, i.e. `Int.bitLength (s a) ≤ bound` for every address `a`. This is a
`Prop`-valued, proof-irrelevant predicate on the explicit parameters `bound` and `s`; the bound is a
noncanonical modelling choice, so it is a hypothesis rather than a registered instance. -/
def IsBoundedCellLength (bound : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ a : ℕ, Int.bitLength (s a) ≤ bound

/-- Remark 3.10.1 (memory bound, unfolding): a state `s` has bounded cell length with bound `bound`
exactly when every cell content has bit length at most `bound`. This is the normal form into which
`IsBoundedCellLength` rewrites, so later statements can `rw` with the predicate instead of unfolding
it by hand. -/
theorem isBoundedCellLength_iff (bound : ℕ) (s : ℕ → ℤ) :
    IsBoundedCellLength bound s ↔ ∀ a : ℕ, Int.bitLength (s a) ≤ bound :=
  sorry

/-- Remark 3.10.1 (memory bound, range form): a state `s` has bounded cell length with bound `bound`
exactly when every cell content lies in the finite range `|s a| < 2 ^ bound`, the concrete content
bound that makes the source's "sizes of numbers stored in the memory cells" restriction visible. -/
theorem isBoundedCellLength_iff_natAbs_lt (bound : ℕ) (s : ℕ → ℤ) :
    IsBoundedCellLength bound s ↔ ∀ a : ℕ, (s a).natAbs < 2 ^ bound :=
  sorry

/-- Remark 3.10.1 (memory bound, monotonicity): the bounded-cell-length condition is monotone in the
bound — a larger bit-length bound only loosens the constraint. This makes the hypothesis usable for
transport between bounds. -/
theorem IsBoundedCellLength.mono {bound bound' : ℕ} {s : ℕ → ℤ}
    (h : IsBoundedCellLength bound s) (hle : bound ≤ bound') :
    IsBoundedCellLength bound' s :=
  sorry

/-- Remark 3.10.1 (memory bound, zero bound): with a zero bit-length bound every cell content has
bit length at most `0`, so every cell holds `0`. This is the extreme case of the realism constraint
and a small concrete model showing the predicate is meaningful and inhabited. -/
theorem isBoundedCellLength_zero_iff (s : ℕ → ℤ) :
    IsBoundedCellLength 0 s ↔ ∀ a : ℕ, s a = 0 :=
  sorry

end Ch3

end
