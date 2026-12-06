/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1_WellBehaved
public import Mathlib.Data.Nat.Size

/-!
# Definition 3.9.1: well-behaved complexity functions for faster integer arithmetic

The source's §3.5 "Faster integer arithmetic" observes that the quadratic-time algorithms of §3.3
for integer multiplication and division "are by no means the fastest possible", and the exercises
that follow (3.41–3.47, in particular the Strassen/Karatsuba-style divide-and-conquer multiplication
of Exercise 3.41) analyze the faster algorithms. Those statements are phrased relative to an
assumed multiplication cost: "we assume that we have an algorithm that multiplies two integers of
length at most `ℓ` in time at most `M (ℓ)`", and "it is convenient (and reasonable) to assume that
`M` is a well-behaved complexity function".

By *well-behaved complexity function* the source means: `M` maps positive integers to positive real
numbers, and for some constant `γ ≥ 1` and all positive integers `a` and `b`,
`1 ≤ M (a + b) / (M a + M b) ≤ γ`. This is the hypothesis every subsequent running-time statement of
§3.5–§3.6 invokes, and its first recorded consequence is Exercise 3.42: a well-behaved complexity
function is strictly increasing.

The reusable owner and its API live in `Ch3.Definition_3_9_1_WellBehaved`. This target file records
the labeled source-facing entry together with small bridges that read the source's prose and its
`γ ≥ 1` normalization on the source's objects, and the `len = Nat.size` reading of the chapter's
length notation that the multiplication-cost statements use.
-/

public section

namespace WellBehavedComplexity

/-- Definition 3.9.1 (1) (well-behaved complexity function): a function `M : ℕ → ℝ` is
*well-behaved*
in the source's sense when it maps positive integers to positive real numbers
(`∀ a, 0 < a → 0 < M a`) and there is a constant `γ` such that for all positive
integers `a` and `b` the subadditivity ratio is bounded, `M (a + b) / (M a + M b) ≤ γ`; the
source normalizes `γ ≥ 1`,
which for a positive `M` is redundant (it follows at `a = b`, see `one_le_gamma`). These are exactly
the two standing hypotheses under which the §3.5–§3.6 running-time statements — starting with the
faster multiplication algorithm of Exercise 3.41 — are made. -/
def isWellBehaved (M : ℕ → ℝ) : Prop :=
  WellBehavedComplexity.WellBehaved M

/-- Definition 3.9.1 (2) (source spelling, lower bound): the source's lower half
`1 ≤ M (a + b) / (M a + M b)` for all positive integers `a`, `b`. On the owner this follows
from its own lower-bound clause `M a + M b ≤ M (a + b)` together with positivity, so it is a
genuine consequence of the definition rather than an extra assumption. -/
theorem source_ratio_lower {M : ℕ → ℝ} (h : WellBehavedComplexity.WellBehaved M)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ M (a + b) / (M a + M b) :=
  WellBehavedComplexity.one_le_ratio h ha hb

/-- Definition 3.9.1 (3) (source spelling, constant `γ ≥ 1`): the source states its constant as a
`γ ≥ 1` with `M (a + b) / (M a + M b) ≤ γ` for all positive `a`, `b`. This bridge exhibits
that `γ` from the owner, so that later running-time statements can name the constant they use when
they need it as data. -/
theorem source_gamma_spec {M : ℕ → ℝ} (h : isWellBehaved M) :
    ∃ γ : ℝ, 1 ≤ γ ∧ ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) / (M a + M b) ≤ γ :=
  sorry

/-- Definition 3.9.1 (4) (recognition criterion): `M` is a well-behaved complexity function exactly
when it is positive on positive integers, satisfies the source's lower bound
`M a + M b ≤ M (a + b)`, and admits a constant `γ` bounding the ratio
`M (a + b) / (M a + M b)` above on positive integers. This `_iff` normal form is the source-faithful
bridge between the prose definition and the reusable owner. -/
theorem isWellBehaved_iff (M : ℕ → ℝ) :
    isWellBehaved M ↔
      (∀ a : ℕ, 0 < a → 0 < M a) ∧
        (∀ a b : ℕ, 0 < a → 0 < b → M a + M b ≤ M (a + b)) ∧
          ∃ γ : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) / (M a + M b) ≤ γ :=
  sorry

/-- Definition 3.9.1 (5) (defining unfolding of the source-facing name): the predicate
`isWellBehaved M` holds exactly when `M` carries the owner
`WellBehavedComplexity.WellBehaved`. -/
theorem isWellBehaved_iff_owner (M : ℕ → ℝ) :
    isWellBehaved M ↔ WellBehavedComplexity.WellBehaved M :=
  sorry

/-- Definition 3.9.1 (6) (the normalization `γ ≥ 1`): the source's presentation assumes the constant
`γ ≥ 1`. For a well-behaved `M` this is automatic — taking `a = b` in the ratio bound gives
`1 ≤ M (2a) / (2 * M a) ≤ γ` — so the source's `γ ≥ 1` clause adds no content to the positivity
and subadditivity conditions. -/
theorem one_le_gamma_of_symm {M : ℕ → ℝ} (h : isWellBehaved M) {γ : ℝ}
    (hγ : ∀ a b : ℕ, 0 < a → 0 < b → M (a + b) / (M a + M b) ≤ γ) : 1 ≤ γ :=
  sorry

/-- Definition 3.9.1 (7) (chapter length notation): in the `Nat.size` reading of the chapter's
`len`,
the length of a positive integer is its bit length, `len n = Nat.size n`, and `0 < len n` exactly
when `n > 0`. This bridge lets the faster-multiplication running-time statements of §3.5–§3.6
state their cost `M (len n)` over `Nat.size`. -/
theorem len_pos_iff_size_pos (n : ℕ) : 0 < n.size ↔ 0 < n :=
  sorry

/-- Definition 3.9.1 (8) (Exercise 3.42, the first consequence): a well-behaved complexity function
is strictly increasing on the positive integers, so a faster algorithm's `M (len n)` may be compared
across lengths. This is the source's immediate use of the definition; see
`WellBehavedComplexity.strictMonoOn_pos` for the reusable form. -/
theorem strictMono_of_isWellBehaved {M : ℕ → ℝ} (h : isWellBehaved M) :
    StrictMonoOn M {n : ℕ | 0 < n} :=
  sorry

end WellBehavedComplexity

-- Canonical anchors for this item: the reusable owner, its data-carrying form, its chosen constant,
-- the source's two conditions and ratio bounds, and the chapter's `len` notation.
#check WellBehavedComplexity.WellBehaved
#check WellBehavedComplexity.WithGamma
#check WellBehavedComplexity.WithGamma.toWellBehaved
#check WellBehavedComplexity.chosenGamma
#check WellBehavedComplexity.pos_apply
#check WellBehavedComplexity.ratio_bounds
#check WellBehavedComplexity.strictMonoOn_pos
#check WellBehavedComplexity.powerLaw
#check WellBehavedComplexity.isWellBehaved
#check Nat.size

end
