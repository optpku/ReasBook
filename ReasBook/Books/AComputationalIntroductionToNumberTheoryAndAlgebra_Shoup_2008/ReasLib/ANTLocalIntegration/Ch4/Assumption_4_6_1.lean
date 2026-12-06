/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_6_1_ThueWitness

/-!
# Assumption 4.6.1 (source §4.6, printed p.90): the hidden (4.7) pair

Source passage (Shoup, §4.6, immediately after Theorem 4.6.1 / source Theorem 4.8):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 108.





The source fixes `n, b, r*, t*` and posits that a pair `(r, t)` with `r ≡ b * t (mod n)`,
`|r| ≤ r*`, `0 < |t| ≤ t*` (condition (4.7) of Theorem 4.6.1) *exists*, while insisting that the
values are not supplied. The reusable data bundle for the pair,
`RationalReconstruction.ThueCongruenceWitness n b rStar tStar`, with its constructor and
projections, lives in `Ch4.Assumption_4_6_1_ThueWitness`; this file keeps the label as the
`Prop`-valued assumption `RationalReconstruction.Assumption_4_6_1`, together with the
pointwise bridge `Assumption_4_6_1_iff` and the helper `nonempty_of_exists_pair` recovering the
assumption from a bare existential for the (4.7) pair. By-product statements of Theorem 4.6.2 are
owned by `Ch4.Remark_4_6_2` and are not restated here.

The two caveats of the passage are deliberately *not* formalized, because neither is a proposition
of the ambient mathematics: that existence is not a consequence of Thue's lemma under the standing
hypothesis is a statement about non-derivability, and that other reasons will guarantee existence
belongs to the applications. Only statements are provided: every proof body is `:= sorry`.
-/

public section

namespace RationalReconstruction

/-- Assumption 4.6.1: for integers `n`, `b`, `r*`, `t*` as in Theorem 4.6.1 there exist integers
`r`, `t` satisfying condition (4.7) — `r ≡ b * t (mod n)`, `|r| ≤ r*`, `0 < |t| ≤ t*` —
but these values are not supplied. The standing hypotheses of Theorem 4.6.1 (`0 ≤ r*`,
`0 < t*`, `n > 2 * r* * t*`) are not folded into the (4.7) condition; `0 < |t|` is implied by
the standing `0 < t*` together with `|t| ≤ t*`. The hidden pair is recorded as the bundled
witness `ThueCongruenceWitness n b rStar tStar` owned by
`Ch4.Assumption_4_6_1_ThueWitness`, whose pointwise view is `IsThueCongruence`; the assumption
itself is the `Prop` asserting that such a bundle is inhabited. -/
abbrev Assumption_4_6_1 (n b rStar tStar : ℤ) : Prop :=
  Nonempty (ThueCongruenceWitness n b rStar tStar)

/-- Specification of `Assumption_4_6_1`: the hidden (4.7) pair exists exactly when some integers
`r`, `t` satisfy the raw-integer condition `IsThueCongruence n b rStar tStar r t`. -/
theorem Assumption_4_6_1_iff (n b rStar tStar : ℤ) :
    Assumption_4_6_1 n b rStar tStar ↔ ∃ r t : ℤ, IsThueCongruence n b rStar tStar r t :=
  sorry

/-- Helper: a bare existential for the (4.7) pair yields the bundled witness, i.e. the
"hidden data" as a `Nonempty` proposition. -/
theorem nonempty_of_exists_pair (n b rStar tStar : ℤ)
    (h : ∃ r t : ℤ, IsThueCongruence n b rStar tStar r t) :
    Nonempty (ThueCongruenceWitness n b rStar tStar) :=
  sorry

/-- Contextual form of `Assumption_4_6_1`: under the standing hypotheses of Theorem 4.6.1
(`0 ≤ r*`, `0 < t*`, `n > 2 * r* * t*`), the assumption is equivalent to the bare existential
for the (4.7) pair. The standing hypotheses are explicit parameters here, not content of (4.7). -/
theorem Assumption_4_6_1_iff_of_theoremContext (n b rStar tStar : ℤ)
    (h_rstar : 0 ≤ rStar) (h_tstar : 0 < tStar) (h_large : n > 2 * rStar * tStar) :
    Assumption_4_6_1 n b rStar tStar ↔ ∃ r t : ℤ, IsThueCongruence n b rStar tStar r t :=
  sorry

end RationalReconstruction

end
