/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1_Digits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Size

open Filter Asymptotics

public section

/-!
# Remark 4.7.2 (source §4.6.1): enough digits suffice, and the periodicity method is useless

Source passage (Shoup, §4.6.1, the observation following the setup of Bob's game):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 110.






The remark makes two mathematically independent points, kept as atomic labeled entries: the
determinacy bridge (1) and the extended-Euclid digit-count bound (2), together with the deferral
companion for the worst-case period claim.

* The "answer is yes" half is exactly the determinacy threshold already owned by
  `remark_4_7_1_determined_by_enough_digits`: once the bound `M` and the digit count `k` satisfy
  `2 * M ^ 2 < 10 ^ k`, the `k` high-order digits pin down `z = s / t`. The entry
  `remark_4_7_2_determined_reuse` below is the source-facing bridge to that owner, phrased over the
  concrete digit data `digitsValue` imported from `Ch4.Remark_4_7_1_Digits`.

* The cost half contrasts the two recovery methods through their digit requirements. The extended
  Euclid method of this subsection needs only the chapter's `len M`, here the concrete `Nat.size M`,
  digits: any digit count `k` meeting Algorithm 4.7.2's correctness threshold
  holds for a suitable k at most twice the bit length of M (`remark_4_7_2_eeaMethod_digits`). The grade-school
  periodicity method must include a whole period, whose worst-case length the source claims is
  `Θ (M)`; that is the deferral companion `remark_4_7_2_worstCasePeriod_isTheta`, which records
  the claim rather than deriving it.

## Context note on Exercises 4.21–4.23

The source defers the *lower* half of the `Θ (M)` claim — the existence of fractions whose decimal
period actually has length `Θ (M)` — to Exercises 4.21–4.23, which are not present in this
repository. This file therefore does not invent an exact `Θ (M)` period function `P`: the two
asymptotic halves of the claim are taken as explicit hypotheses on `P`, and only the digit-count
form `M.size ≤ k` is attributed to the extended Euclid method.
-/

/-- Remark 4.7.2 (1), the "yes" half: Bob knows an upper bound `M` on the denominator `t`, and
enough high-order digits `10 ^ k > 2 * M ^ 2` then determine `z = s / t` uniquely among fractions
`s' / t'` with `0 ≤ s' < t' ≤ M` whose `k` high-order digits `digitsValue` agree. This is the
thin source-facing bridge to `remark_4_7_1_determined_by_enough_digits`. -/
theorem remark_4_7_2_determined_reuse (M k s t s' t' : ℕ)
    (hk : 1 ≤ k) (hbig : 2 * M ^ 2 < 10 ^ k)
    (hlt : s < t) (hle : t ≤ M) (hlt' : s' < t') (hle' : t' ≤ M)
    (hagree : digitsValue s t k = digitsValue s' t' k) :
    (s : ℚ) / t = (s' : ℚ) / t' :=
  sorry

/-- Remark 4.7.2 (2), the cost half: the digit requirement of the extended Euclid method of this
subsection is the explicit bound `Nat.size M`, the chapter's `len M`. Any digit count `k` that
realizes Algorithm 4.7.2's correctness threshold `2 * M ^ 2 < 10 ^ k` is at least that large. This
is the source's `O (len M)` statement read as a digit count rather than as a machine cost; the
restriction `M ≥ 2` is a formal side condition (`Nat.size` and `len` differ at `M = 1` only), not
a source restriction. -/
theorem remark_4_7_2_eeaMethod_digits (M : ℕ) (hM : 0 < M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * M.size ∧ 2 * M ^ 2 < 10 ^ k :=
  sorry

/-- Deferral companion for Remark 4.7.2 (Exercises 4.21–4.23): the source states, without proof,
that the length of the period of the grade-school decimal expansion can be `Θ (M)` in the worst
case. Here `P M` is required to be the worst-case decimal pre-period-plus-period length for
fractions with denominator bound `M`; the two eventual estimates are hypotheses encoding the
deferred source claim, so this theorem only converts that claim into asymptotic form. It is not a
consequence of the passage, and arbitrary `ℕ`-valued functions need not satisfy these hypotheses. -/
theorem remark_4_7_2_abstractPeriodEnvelope_isTheta (P : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ᶠ M : ℕ in atTop, c * (M : ℝ) ≤ (P M : ℝ))
    (hhigh : ∀ᶠ M : ℕ in atTop, (P M : ℝ) ≤ C * (M : ℝ)) :
    (fun M : ℕ ↦ (P M : ℝ)) =Θ[atTop] (fun M : ℕ ↦ (M : ℝ)) :=
  sorry

-- Anchors of this remark: the chapter's length owner `Nat.size`, the asymptotic vocabulary
-- `Asymptotics.IsBigO` / `Asymptotics.IsTheta`, and the concrete digit data `digitsValue` used by
-- the yes-clause.
#check digitsValue
#check Nat.size
#check Asymptotics.IsBigO
#check Asymptotics.IsTheta


/-- A positive period of the eventual decimal digit sequence. -/
def DecimalTailPeriod (s t p : ℕ) : Prop :=
  0 < p ∧ ∃ start : ℕ, 1 ≤ start ∧ ∀ i ≥ start, digits s t (i + p) = digits s t i

theorem decimal_tail_period_exists (s t : ℕ) (hst : s < t) :
    ∃ p, DecimalTailPeriod s t p := by
  sorry

noncomputable def decimalTailLength (s t : ℕ) : ℕ := by
  classical
  exact if h : s < t then Nat.find (decimal_tail_period_exists s t h) else 0

/-- The longest minimal period among the rational numbers considered in the game. -/
noncomputable def worstDecimalTailLength (M : ℕ) : ℕ :=
  (Finset.Icc 1 M).sup (fun t ↦ (Finset.range t).sup (fun s ↦ decimalTailLength s t))

theorem remark_4_7_2_worstCasePeriod_isTheta :
    (fun M : ℕ ↦ (worstDecimalTailLength M : ℝ)) =Θ[atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  sorry

end
