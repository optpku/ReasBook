/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_5_2_EEA
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_10_3_Thue

/-!
# Exercise 4.5.2 (source §4.5, after "Theorem 4.7 (Effective Thue's lemma)"): the EEA read-off

Source passage (Shoup, §4.5):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 105.





The EEA table is the project's existing `ReconstructionState n b` (`Ch4.Exercise_4_7_2_ErrorTerm`),
and the source's "first remainder that falls below `r*`" is the strict-crossing predicate
`Int.CrossingIndex` of the imported foundation module `Ch4.Exercise_4_5_2_EEA`. The "job" the
read-off must do is exactly the conclusion of Theorem 4.7,

> `r ≡ b · t (mod n)`, `0 ≤ r < r*`, and `0 < |t| < t*`,

whose reusable existential owner is `Int.exists_thue` (`Ch2.Theorem_2_10_3_Thue`).

The item is stated as the source's three read-off clauses, split atomically with contiguous
suffixes:

* `(1)` the congruence `S.r j ≡ b · S.t j (mod n)`;
* `(2)` the resultant bound package `0 ≤ S.r j < r*`;
* `(3)` the denominator bound package `0 < |S.t j| < t*`.

The source asserts existence and the two bounds only; it makes no optimality claim for the
crossing-index remainder, so `Int.thueOptimum` appears below solely as a canonical `#check`
anchor and is not identified with `S.r j`.

The file carries statements only: every proof body is `:= sorry`.
-/

public section

namespace Int

variable {n b : ℕ}

/-- Exercise 4.5.2 (1): the congruence clause of the extended Euclidean algorithm read-off of
Theorem 4.7 (effective Thue's lemma). Let `S` be the EEA table for input `(n, b)`, let `0 < r* ≤ n`,
and let `j` be the first remainder in the sequence that falls below `r*`
(`Int.CrossingIndex S r* j`). Then setting `r := S.r j` and `t := S.t j`, the Bézout identity of the
table yields `r ≡ b · t (mod n)`. -/
theorem effectiveThue_selection_congruence (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : CrossingIndex S rStar j) :
    S.r j ≡ (b : ℤ) * S.t j [ZMOD (n : ℤ)] :=
  sorry

/-- Exercise 4.5.2 (2): the resultant bound clause of the read-off: at the crossing index the
remainder `r := S.r j` satisfies `0 ≤ r < r*`, the first half of the Theorem 4.7 conclusion
(`0 ≤ r < r*`). -/
theorem effectiveThue_selection_resultant_bound (S : ReconstructionState n b) (hS : S.IsSourceTrace)
    {rStar : ℤ} {j : ℕ} (hr : 0 < rStar) (hj : CrossingIndex S rStar j) :
    0 ≤ S.r j ∧ S.r j < rStar :=
  sorry

/-- Exercise 4.5.2 (3): the denominator bound clause of the read-off: with `0 < r* ≤ n < r* · t*`
and the crossing index `j`, the coefficient `t := S.t j` satisfies `0 < |t| < t*`, the second half
of the Theorem 4.7 conclusion (`0 < |t| < t*`). -/
theorem effectiveThue_selection_t_bound (S : ReconstructionState n b) (hS : S.IsSourceTrace)
    {rStar tStar : ℤ} {j : ℕ}
    (hj : CrossingIndex S rStar j) (hr : 0 < rStar) (hn : rStar ≤ (n : ℤ))
    (h : (n : ℤ) < rStar * tStar) :
    0 < (S.t j).natAbs ∧ (S.t j).natAbs < tStar.natAbs :=
  sorry

end Int

-- Canonical anchors for this item: the Theorem 4.7 conclusion is owned by `Int.exists_thue`, the
-- optimal resultant by `Int.thueOptimum`, and the EEA-table selection rule by `Int.CrossingIndex`.
#check @Int.exists_thue
#check @Int.thueOptimum
#check @Int.CrossingIndex
#check @Int.effectiveThue_selection_congruence
#check @Int.effectiveThue_selection_resultant_bound
#check @Int.effectiveThue_selection_t_bound

end
