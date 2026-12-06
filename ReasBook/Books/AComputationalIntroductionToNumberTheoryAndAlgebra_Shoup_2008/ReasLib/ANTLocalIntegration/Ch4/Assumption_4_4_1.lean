/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_1_Bound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_1_Instances
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_1
public import Mathlib.Data.Int.ModEq

/-!
# Assumption 4.4.1 (Shoup §4.4): the standing hypotheses on `A`, `B`, `M`, `M'`, `ℓ`

The source (Shoup, §4.4 "Speeding up algorithms via modular computation") fixes two `m × m`
integer matrices `A`, `B` with large entries and the product `C := AB`, with entries given by
equation (4.1) (`c_{rt} = ∑_{s = 1}^{m} a_{rs} b_{st}`, formalized in `Ch4.Exercise_4_4_1`).
Assumption 4.4.1 then imposes the standing hypotheses of the whole section:

* `M` is the maximum absolute value of the entries of `A` and `B`, so that the entries of `C` are
  bounded in absolute value by `M' := M ^ 2 * m`;
* `ℓ := len(M)`, the bit-length of `M`;
* the simplifying standing assumption `m ≤ M` (reasonable because the method targets large `M`,
  say greater than `2 ^ 100`).

## Translation

* the source's indices `r, s, t = 1, …, m` are `Fin m` values, matching `Ch4.Exercise_4_4_1` and
  `Ch4.Exercise_4_4_3`;
* the entries are `ℤ`-valued, as the source's entries are large integers;
* `M' := M ^ 2 * m` is the reusable owner `Matrix.Bound m M`, from the foundation module
  `Ch4.Assumption_4_4_1_Bound`;
* `ℓ := len(M)` is the reusable owner `Matrix.lenBound M = Nat.size M.natAbs`, from the
  foundation module `Ch4.Assumption_4_4_1_Bound`;
* the concrete product-entry bound is the companion theorem
  `Matrix.abs_entry_mul_le_bound` of `Ch4.Assumption_4_4_1_Instances`.

This file is thin: it carries the single labeled source-facing entry plus the canonical anchor
block.
Statements only; every proof body is `:= sorry`.
-/

public section

namespace Matrix

/-- Assumption 4.4.1 [`M' := M ^ 2 * m`, `ℓ := len(M)`,
`|c_{rt}| ≤ M'`]: the source takes `M` to be the (nonnegative) maximum
absolute value of the entries of the `m × m` integer matrices `A`, `B`, so every entry is
bounded by `M`, and concludes that the entries of the
product `C := AB` are bounded in absolute value by `M' := M ^ 2 * m`, owned by
`Matrix.Bound m M`. The bit-length `ℓ := len(M)` is the foundation owner
`Matrix.lenBound M`. The source additionally assumes `m ≤ M`; that standing hypothesis is not
derived here and belongs on downstream statements. -/
theorem abs_entry_mul_le_bound' (m : ℕ) (M : ℤ) (hM : 0 ≤ M)
    {A B : Matrix (Fin m) (Fin m) ℤ}
    (hA : ∀ r s, |A r s| ≤ M) (hB : ∀ s t, |B s t| ≤ M) (r t : Fin m) :
    |(A * B) r t| ≤ Matrix.Bound m M :=
  sorry

end Matrix


-- Canonical anchors for this item: the `M'` and `ℓ` data owners with their defining equations,
-- and the entry rule (4.1) of the product `C := AB`.
#check Matrix.Bound
#check Matrix.Bound_def
#check Matrix.lenBound
#check Matrix.lenBound_def
#check @Matrix.Bound
#check @Matrix.lenBound
#check @Matrix.mul_apply
#check Matrix.abs_entry_mul_le_bound

end
