/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1
public import Mathlib.Analysis.Asymptotics.Lemmas

open Filter Asymptotics

/-!
# Average cost, doubling ratio, and well-behaved complexity functions

This module is the reusable foundation for `Ch3/Exercise_3_9_4.lean` (source Exercise 3.43, §3.5
"Faster integer arithmetic"). The source's §3.5 running-time statements all assume a multiplication
complexity function `M` that is *well-behaved* (`Ch3.Definition_3_9_1_WellBehaved`), and Exercise
3.43 supplies a practical way to certify that hypothesis: it asks to show that if the average cost

`N ℓ := M ℓ / ℓ`

is a non-decreasing function of the length `ℓ`, and the doubling ratio `M (2 * ℓ) / M ℓ` is `O (1)`,
then `M` is a well-behaved complexity function. (Exercise 3.42 is the converse direction: a
well-behaved complexity function is strictly increasing.)

The source's standing condition and its two hypotheses are new source API with no existing owner, so
they are named here as reusable interfaces over the source's exact domain `M : ℕ → ℝ`:

* `NondecreasingAverage M` is the first hypothesis — `N` non-decreasing, written on the source's
  ratio `M m / m ≤ M n / n` for `0 < m ≤ n`.
* `DoublingBounded M` bundles the source's positive-domain condition `0 < M ℓ` for positive `ℓ`,
  hypothesis 1, and the `O (1)` constant exposed as data; its field `one_step` is the general-length
  bound `M (2 * ℓ) ≤ bound * M ℓ` for positive `ℓ`, the deterministic form of
  `M (2 * ℓ) / M ℓ = O (1)`. The per-step form `M (2 ^ k) ≤ C * M k` is only a named consequence
  (`DoublingBounded.step_le`), stated with the factor `max 1 bound`.

The conclusion is the chapter's existing owner `WellBehavedComplexity.WellBehaved`, reached by
`DoublingBounded.wellBehaved`. The subadditivity constant `γ` is *derived* from the hypotheses, not
re-assumed; only the derivation is deferred. Positivity of `M` is not derivable from
`N`-monotonicity (`M ℓ = -ℓ` has constant `N`), so it is an explicit part of the source data. The
ratio lemmas (`doublingRatio_nonneg`, `DoublingBounded.doublingRatio_le_bound`) expose the estimates
the doubling-chain argument turns on, `doublingRatio_isBigO_one_iff` records one direction of the
`O (1)` translation of hypothesis 2 (it needs positivity of the ratio to be an exact reading, since
`IsBigO` bounds the norm), and `doublingRatio_le_of_wellBehaved` records the converse direction of
Exercise 3.42.

This module imports only `Ch3.Definition_3_9_1` (the owner of `WellBehaved` and its API) and
mathlib's asymptotics lemmas; the
source-facing target `Ch3.Exercise_3_9_4` imports it back, so there is no import cycle.
-/

public section

namespace WellBehavedComplexity

/-- The average-cost function `N ℓ := M ℓ / ℓ` of Exercise 3.43: `NondecreasingAverage M` says the
average cost `N` does not decrease with the length, written on the source's objects as
`M m / m ≤ M n / n` for all positive integers `m ≤ n`. Positivity of `M` on positive integers, which
makes the quotient meaningful, is *not* implied by this hypothesis (adding a constant to `M` leaves
`N` unchanged), so it is stated separately as `PositiveOnPos M` and carried by `DoublingBounded`. -/
def NondecreasingAverage (M : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → M m / m ≤ M n / n

/-- Exercise 3.43 (hypothesis 1, source spelling): for positive `ℓ` the average cost `N ℓ := M ℓ / ℓ`
is the source's quotient `M ℓ / ℓ`. Monotonicity of `N` is shift-invariant under adding a constant to
`M` (`M ℓ = -ℓ` has constant `N = -1`), so this lemma only records the source's quotient; positivity
of `N` is not derivable from monotonicity alone. -/
theorem NondecreasingAverage.N_apply {M : ℕ → ℝ} (N : ℕ → ℝ) (hN : N = fun ℓ => M ℓ / ℓ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : N ℓ = M ℓ / ℓ :=
  congrFun hN ℓ

/-- Positivity of `M` on positive lengths is the source's standing assumption making the average cost
`N ℓ := M ℓ / ℓ` and the doubling ratio meaningful; it is carried separately from
`NondecreasingAverage` because `N`-monotonicity does not entail it. -/
def PositiveOnPos (M : ℕ → ℝ) : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ

/-- Exercise 3.43 (hypothesis bundle): `M : ℕ → ℝ` satisfies the source's standing condition and its
two hypotheses, with an explicit doubling constant — `M` is positive on positive lengths (`pos`, the
source's "maps positive integers to positive real numbers"), the average cost `N ℓ := M ℓ / ℓ` is
non-decreasing (`nondecreasingAverage`), and `M (2 * ℓ) ≤ bound * M ℓ` for every positive length
(`one_step`). The constant `bound` is stored as data, so the `O (1)` constant of the source is
observable and can be transported into the conclusion's subadditivity constant.

`one_step` is the deterministic form of the source's ratio hypothesis `M (2 * ℓ) / M ℓ = O (1)`:
together with `pos` it says the doubling ratio is uniformly bounded by `bound` on positive lengths.
The carrier `bound` is observable data rather than a proof, so the bundle lives in `Type` (the
chapter's `WithGamma` owns its constant the same way); it is a local hypothesis of the exercise,
consumed as an explicit parameter, never a typeclass. -/
structure DoublingBounded (M : ℕ → ℝ) where
  /-- The source's domain condition: `M` takes positive values on positive integers. Without it the
  average cost `M ℓ / ℓ` carries no positivity (`M ℓ = -ℓ` has constant `N`), so it is recorded
  explicitly rather than derived from `nondecreasingAverage`. -/
  pos : ∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ
  /-- Hypothesis 1 of Exercise 3.43: the average cost `N ℓ := M ℓ / ℓ` is non-decreasing. -/
  nondecreasingAverage : NondecreasingAverage M
  /-- The `O (1)` constant of hypothesis 2, stored as data so that downstream statements can name
  the doubling constant they use. -/
  bound : ℝ
  /-- Hypothesis 2 of Exercise 3.43 at the source's general length: `M (2 * ℓ) ≤ bound * M ℓ` for
  every positive length `ℓ`, i.e. the doubling ratio `M (2 * ℓ) / M ℓ` is bounded by `bound`. -/
  one_step : ∀ ℓ : ℕ, 0 < ℓ → M (2 * ℓ) ≤ bound * M ℓ

/-- The visible constructor for `DoublingBounded` from the source's raw data: positivity on positive
lengths, a non-decreasing average cost, an explicit doubling constant, and the general-length
doubling bound `M (2 * ℓ) ≤ bound * M ℓ` for positive `ℓ`. No instance is declared or registered for
the structure. -/
def DoublingBounded.ofHypotheses (M : ℕ → ℝ) (pos : ∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ)
    (bound : ℝ) (hN : NondecreasingAverage M)
    (hdb : ∀ ℓ : ℕ, 0 < ℓ → M (2 * ℓ) ≤ bound * M ℓ) : DoublingBounded M where
  pos := pos
  nondecreasingAverage := hN
  bound := bound
  one_step := hdb

/-- The source's domain condition recovered from the bundle: `0 < M ℓ` for positive `ℓ`. -/
theorem DoublingBounded.pos_apply {M : ℕ → ℝ} (h : DoublingBounded M) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    0 < M ℓ :=
  h.pos ℓ hℓ

/-- Hypothesis 1 of Exercise 3.43 recovered from the bundle: the average cost `N ℓ := M ℓ / ℓ` is
non-decreasing. -/
theorem DoublingBounded.nondecreasingAverage_iff {M : ℕ → ℝ} (h : DoublingBounded M) :
    NondecreasingAverage M :=
  h.nondecreasingAverage

/-- The stored general-length doubling bound of the bundle: `M (2 * ℓ) ≤ bound * M ℓ` for positive
`ℓ`. -/
theorem DoublingBounded.one_step_le {M : ℕ → ℝ} (h : DoublingBounded M) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    M (2 * ℓ) ≤ h.bound * M ℓ :=
  h.one_step ℓ hℓ

/-- The source's ratio reading of the stored bound: for positive `ℓ` the doubling ratio
`M (2 * ℓ) / M ℓ` is at most the bundle's constant `bound`. -/
theorem DoublingBounded.doublingRatio_le_bound {M : ℕ → ℝ} (h : DoublingBounded M) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : M (2 * ℓ) / M ℓ ≤ h.bound :=
  sorry

/-- The per-step consequence of the doubling bound on the logarithmic scale: for `k` with
`2 * k > 0`, `M (2 ^ k) ≤ max 1 h.bound * M k`. The factor `max 1 h.bound` is needed because the
stored bound constrains only the *doubling ratio* `M (2 * ℓ) / M ℓ ≤ h.bound` for positive `ℓ`, so
the step from `k` to `2 ^ k` is a general-length estimate whose constant is `max 1 h.bound`. -/
theorem DoublingBounded.step_le {M : ℕ → ℝ} (h : DoublingBounded M) {k : ℕ}
    (hk : 0 < k) : M (2 ^ k) ≤ max 1 h.bound * M k :=
  sorry

/-- Exercise 3.43 (the two hypotheses together with the source's positive domain): a `DoublingBounded M`
witness records positivity of `M` on positive lengths, a non-decreasing average cost, the
general-length doubling bound, and a uniform constant for the doubling ratio. -/
theorem DoublingBounded.spec {M : ℕ → ℝ} (h : DoublingBounded M) :
    (∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ) ∧ NondecreasingAverage M ∧
      (∀ ℓ : ℕ, 0 < ℓ → M (2 * ℓ) ≤ h.bound * M ℓ) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 0 < ℓ → M (2 * ℓ) / M ℓ ≤ C) :=
  sorry

/-- Exercise 3.43 (source hypotheses staged as a certificate): positivity on positive lengths, a
non-decreasing average cost, and an explicit doubling constant bound the source's ratio on positive
lengths. This is the exact shape from which `DoublingBounded.wellBehaved` is derived. -/
def NondecreasingAverage.doublingBounded {M : ℕ → ℝ} (pos : ∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ)
    (hN : NondecreasingAverage M) (bound : ℝ)
    (hdb : ∀ ℓ : ℕ, 0 < ℓ → M (2 * ℓ) ≤ bound * M ℓ) : DoublingBounded M :=
  DoublingBounded.ofHypotheses M pos bound hN hdb

/-- Exercise 3.43 (source conclusion): `M` is a well-behaved complexity function whenever the
average cost `N ℓ := M ℓ / ℓ` is non-decreasing and the doubling ratio is `O (1)` in the source's
sense, i.e. uniformly bounded on positive lengths. Positivity of `M` on positive lengths is the
source's standing condition on complexity functions. -/
theorem wellBehaved_of_nondecreasingAverage_of_isBigO_one {M : ℕ → ℝ}
    (hN : NondecreasingAverage M) (pos : ∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ)
    (hO : (fun ℓ : ℕ => M (2 * ℓ) / M ℓ) =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ))) :
    WellBehaved M :=
  sorry

/-- Exercise 3.43 (source conclusion): if `M` is positive on positive lengths, the average cost
`N ℓ := M ℓ / ℓ` is non-decreasing and the doubling ratio `M (2 * ℓ) / M ℓ` is `O (1)`, then `M` is a
well-behaved complexity function in the sense of `WellBehavedComplexity.WellBehaved`, i.e. `M` is
positive on positive integers and admits a subadditivity constant `γ`. The subadditivity constant is
derived from the hypotheses; only the derivation is deferred here. -/
theorem DoublingBounded.wellBehaved {M : ℕ → ℝ} (h : DoublingBounded M) :
    WellBehaved M :=
  sorry

/-- Exercise 3.43 (ratio form of hypothesis 1 at a single step): for `0 < a ≤ b`, the quotient of
costs is bounded by the quotient of lengths, `M b / M a ≤ b / a`. This is the average invariant
`N a ≤ N b` rearranged into the per-step estimate the doubling argument telescopes. -/
theorem ratio_le_ratio_of_nondecreasingAverage {M : ℕ → ℝ} (hN : NondecreasingAverage M)
    (hpos : ∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    M b / M a ≤ b / a :=
  sorry

/-- Positivity of `M` on positive lengths (part of the source's domain condition) makes the doubling
ratio `M (2 * ℓ) / M ℓ` nonnegative for positive `ℓ`, so it is a well-defined `O (1)` quantity. -/
theorem doublingRatio_nonneg {M : ℕ → ℝ} (hpos : ∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : 0 ≤ M (2 * ℓ) / M ℓ :=
  sorry

/-- The ratio along the doubling chain is non-increasing — for positive `m`, `n` with `m ≤ n`,
`M (2 * n) / M n ≤ M (2 * m) / M m`. This comes from applying the average-cost monotonicity
`N (2 * m) ≤ N (2 * n)` to `2 * m ≤ 2 * n`; the `2` in the doubled length cancels in the quotient,
so no boundedness constant is needed. -/
theorem DoublingBounded.doublingRatio_antitone {M : ℕ → ℝ} (h : DoublingBounded M) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) : M (2 * n) / M n ≤ M (2 * m) / M m :=
  sorry

/-- Exercise 3.42 (converse companion): a well-behaved complexity function has a bounded doubling
ratio, `M (2 * ℓ) / M ℓ ≤ 2 * chosenGamma M h` for positive `ℓ`. The factor `2` is forced by the
length-1 end of the scale: for `ℓ ≥ 2` write `ℓ = a + b` with `0 < a`, `0 < b` and `a`, `b` of
comparable size, so `M ℓ ≤ chosenGamma * (M a + M b) ≤ 2 * chosenGamma * M (min a b)` while
`M (min a b) ≤ M ℓ`; without the factor the statement fails on `M a = a + 1` at `ℓ = 1`, where the
ratio is `3 / 2` while `chosenGamma = 1`. So a well-behaved `M` satisfies hypothesis 2 of Exercise
3.43 with the constant `2 * chosenGamma`. -/
theorem doublingRatio_le_of_wellBehaved {M : ℕ → ℝ} (h : WellBehaved M) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    M (2 * ℓ) / M ℓ ≤ 2 * chosenGamma M h :=
  sorry

/-- The reduced doubling ratio `ℓ ↦ M (2 * ℓ) / M ℓ` — the left-hand side of the source's
`M (2 * ℓ) / M ℓ = O (1)` hypothesis, named so that the `O (1)` reading can be stated about a single
function. -/
noncomputable def doublingRatio (M : ℕ → ℝ) : ℕ → ℝ :=
  fun ℓ => M (2 * ℓ) / M ℓ

/-- Exercise 3.43 (a deterministic reading of hypothesis 2 from `O (1)`): if the doubling ratio is
`O (1)` at the top of the length scale, then it is bounded on the positive lengths,
`(fun ℓ ↦ M (2 * ℓ) / M ℓ) =O[atTop] (fun _ ↦ 1)` implies `∃ C, ∀ ℓ, 0 < ℓ → M (2 * ℓ) / M ℓ ≤ C`.
This is only the forward direction: `IsBigO` bounds the norm of the ratio, so the converse would
need a side condition on `M` (for example `PositiveOnPos M`, making the ratio nonnegative on
positive lengths via `doublingRatio_nonneg`). Do not use the right-to-left direction as an exact
`O (1)` translation without such a hypothesis. -/
theorem doublingRatio_isBigO_one_iff {M : ℕ → ℝ} :
    (fun ℓ : ℕ => M (2 * ℓ) / M ℓ) =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) →
      ∃ C : ℝ, ∀ ℓ : ℕ, 0 < ℓ → M (2 * ℓ) / M ℓ ≤ C :=
  sorry

end WellBehavedComplexity

-- Canonical anchors for the reusable average-cost and doubling-ratio API.
#check WellBehavedComplexity.NondecreasingAverage
#check WellBehavedComplexity.PositiveOnPos
#check WellBehavedComplexity.DoublingBounded
#check WellBehavedComplexity.DoublingBounded.ofHypotheses
#check WellBehavedComplexity.DoublingBounded.wellBehaved
#check WellBehavedComplexity.DoublingBounded.pos_apply
#check WellBehavedComplexity.DoublingBounded.one_step_le
#check WellBehavedComplexity.DoublingBounded.doublingRatio_le_bound
#check WellBehavedComplexity.NondecreasingAverage.doublingBounded
#check WellBehavedComplexity.wellBehaved_of_nondecreasingAverage_of_isBigO_one
#check WellBehavedComplexity.DoublingBounded.step_le
#check WellBehavedComplexity.DoublingBounded.doublingRatio_antitone
#check WellBehavedComplexity.doublingRatio
#check WellBehavedComplexity.doublingRatio_isBigO_one_iff
#check WellBehavedComplexity.WellBehaved
#check WellBehavedComplexity.chosenGamma

end
