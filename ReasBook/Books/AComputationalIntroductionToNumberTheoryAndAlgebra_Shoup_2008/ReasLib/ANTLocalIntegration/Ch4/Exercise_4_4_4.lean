/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_4_1_Residue

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_3
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Exercise 4.4.4: balanced remainders are required to recover the entries of `C`

The source passage (Shoup §4.4, immediately after the derivation of (4.6)) draws the algorithmic
conclusion of the balanced-representative technique:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 103.



The passage itself states the algorithmic conclusion; it refers back to the preceding discussion,
where correctness of the modular computation was established (equations (4.3)–(4.6)). The positive
content is recorded below, together with the contrast with least non-negative remainders, which is
recorded only as an anchor comment.

* `Exercise 4.4.4 (1)` is the positive claim. A computation taken modulo `n` is *lossless* for the
  entry `c_{rt}` whenever the computed number `c'_{rt}` satisfies the source's two standing
  side conditions: the computation is congruent modulo `n` to the true entry,
  `c_{rt} ≡ c'_{rt} (mod n)`, and the remainder is chosen *balanced*,
  `-n/2 ≤ c'_{rt} < n/2`, under the source's hypothesis `n > 2 * M'` together with the entry
  bounds `|c_{rt}| ≤ M'` and `|c'_{rt}| ≤ M'`. Under these hypotheses the balanced remainder
  *is* the true entry, `c_{rt} = c'_{rt}`; hence recovering the entries of `C` from their residues
  modulo `n` is exact. This is the thin source-facing bridge over the canonical chain already owned
  by `Ch4.Exercise_4_4_3` (`Matrix.eq_of_modEq_of_balanced`).

The contrast that makes the word "balanced" essential is the source's remark that one must not use
the more usual "least non-negative" remainders. It is not a numbered theorem of the source, so it
is recorded only as a comment next to the least-non-negative anchors `Int.emod_nonneg`
(`n ≠ 0 → 0 ≤ c % n`, reading `c % n` as mathlib's `Int.emod c n`) and `Int.emod_lt_of_pos`
(`0 < n → c % n < n`), which specify the least-non-negative remainder in `[0, n)` in the
source's positive-`n` setting.

The nearest mathlib notion, `ZMod.valMinAbs`, is *not* the source's interval: by its specification
`ZMod.valMinAbs_spec` it satisfies `x.valMinAbs * 2 ∈ Set.Ioc (-n) n`, i.e. it lies in the
reflected half-open interval `(-n/2, n/2]`. For example `ZMod.valMinAbs (5 : ZMod 10) = 5` and
`ZMod.valMinAbs (6 : ZMod 10) = -4`, both in `(-5, 5]` but the first outside `[-5, 5)`. It is
therefore exposed below only as a checked contrast, not as a formalization of `[-n/2, n/2)`;
the source interval is formalized directly in the theorem's hypotheses.

Statements only: every proof body is `:= sorry`.
-/

public section

namespace Matrix

/-- Exercise 4.4.4 (1): *computing the entries of `C` modulo `n` with balanced remainders suffices
to recover them.* If the true entry `c` of `C := AB` and the computed number `c'` satisfy the
source's congruence `c ≡ c' [ZMOD n]` (the residue of `c` modulo `n`), if `c'` is a balanced
remainder in the interval `[-n/2, n/2)`, if `n > 2 * M'`, and if both the entry `c` and the computed
value `c'` are bounded by `|c| ≤ M'` and `|c'| ≤ M'`, then `c'` determines `c` exactly,
`c = c'`.
The bound on `c'` is a necessary well-posedness condition, inherited from the setup of the
preceding item: without `|c'| ≤ M'` the claim is false, since `n = 10`, `M' = 3`, `c = -4`,
`c' = 2` satisfy `|c| ≤ M'`, `2 * M' < n`, and the balanced bounds, yet `c ≠ c'`. This is the
per-entry form of the canonical owner `Matrix.eq_of_modEq_of_balanced` of
`Ch4.Exercise_4_4_3`. -/
theorem balancedEntry_determines_entry {n c c' M' : ℤ} (h : c ≡ c' [ZMOD n]) (hn : 2 * M' < n)
    (hM : |c| ≤ M') (hlower : -n ≤ 2 * c') (hupper : 2 * c' < n) :
    c = c' :=
  sorry

-- Contrast with mathlib's nearest representative: `ZMod.valMinAbs` targets the doubled interval
-- `Set.Ioc (-n) n`, i.e. `(-n/2, n/2]`, whereas Shoup requires `[-n/2, n/2)`. The conventions
-- differ at the boundary: in `ZMod 10`, `valMinAbs 5 = 5` is inside `[-5, 5)` but outside
-- `(-5, 5]`, while `valMinAbs 6 = -4`. No new declaration is introduced; the specification is
-- checked in the anchor block below, and the source interval is stated directly in
-- `balancedEntry_determines_entry`.


/-- Reduce the representative and take the source's left-closed balanced lift. -/
theorem recover_from_balanced_remainder {n c a M' : ℤ} (h : c ≡ a [ZMOD n])
    (hn : 2 * M' < n) (hM : |c| ≤ M') :
    Ch4.leastNonnegativeBalancedResidue n (a % n) = c := by
  sorry

end Matrix

-- Canonical anchors: the source's entry bound `M'`, the balanced-recovery chain of §4.4,
-- the contrasted representative API `ZMod.valMinAbs`, and the modular-arithmetic primitives.
#check Matrix.eq_of_modEq_of_balanced
#check Matrix.balancedEntry_determines_entry
#check ZMod.valMinAbs
#check ZMod.coe_valMinAbs
#check ZMod.natAbs_valMinAbs_le
-- Contrast (not the source interval): mathlib's `valMinAbs` lives in `(-n/2, n/2]`.
#check ZMod.valMinAbs_spec
#check ZMod.valMinAbs_mem_Ioc
#check @Int.ModEq
#check @Int.modEq_iff_dvd
-- The "more usual least non-negative" remainder in `[0, n)` for positive `n` (contrast comment,
-- not a separate source theorem).
#check @Int.emod_nonneg
#check @Int.emod_lt_of_pos

end
