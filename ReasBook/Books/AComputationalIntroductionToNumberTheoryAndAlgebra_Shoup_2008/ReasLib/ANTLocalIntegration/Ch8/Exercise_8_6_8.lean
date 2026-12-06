/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Exercise 8.6.8 (book Exercise 8.41): the probability that some bin is empty

Suppose `n` balls are thrown into `m` bins. Let `𝒜` be the event that there is some bin that is
empty. Assuming that the throws are mutually independent, and that `n ≥ m (log m + t)` for some
`t ≥ 0`, show that `P[𝒜] ≤ e^{-t}`.

The experiment is the reusable §8.6 owner `BallsAndBins.Setup Ω`: a finite ball set `I` (size `n`),
a finite bin set `S` (size `m`), and coordinates `X : I → Ω → S` recording the bin of each ball.
The event `𝒜 = B.emptyBinEvent` is concrete data in `Set Ω`: the set of outcomes `ω` for which some
bin `s ∈ S` receives no ball, i.e. `B.bin s ω = 0`. Uniformity is `B.IsUniform`, mutual
independence is `iIndepFun B.X B.P`, and `P[𝒜]` is `B.P.real B.emptyBinEvent`.

The logarithm `log` in the source is the natural logarithm `Real.log` and `e^{-t}` is
`Real.exp (-t)`. The source states `n ≥ m (log m + t)` with only `t ≥ 0`; the bound needs the
bin count `m` to be positive, so `0 < Fintype.card B.S` is made an explicit hypothesis, together
with `Nonempty B.S`. The probabilistic content is exposed in three steps:
`bin_eq_zero_measurableSet` (each single-bin event is measurable), `measureReal_bin_eq_zero` (its
mass is `((m - 1) / m) ^ |I|`), and `emptyBin_prob_compl_le` (Boole's inequality
`P[𝒜] ≤ m * ((m - 1) / m) ^ |I|`).
-/

open MeasureTheory ProbabilityTheory

public section

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

namespace BallsAndBins

namespace Setup

/-- The event `𝒜` of `Exercise 8.6.8` (book Exercise 8.41): there is some bin that is empty,
i.e. the set of outcomes `ω` for which `B.bin s ω = 0` for some bin `s ∈ S`. -/
def emptyBinEvent (B : Setup Ω) : Set Ω :=
  {ω | ∃ s : B.S, B.bin s ω = 0}

/-- Membership in `𝒜`: an outcome lies in the empty-bin event exactly when some bin receives no
ball. -/
theorem mem_emptyBinEvent_iff (B : Setup Ω) (ω : Ω) :
    ω ∈ B.emptyBinEvent ↔ ∃ s : B.S, B.bin s ω = 0 := sorry

/-- Normal form of the empty-bin event as the union over bins of the events
`{ω | B.bin s ω = 0}`, the form to which Boole's inequality is applied. -/
theorem emptyBinEvent_eq_iUnion (B : Setup Ω) :
    B.emptyBinEvent = ⋃ s : B.S, {ω | B.bin s ω = 0} := sorry

/-- Each single-bin event `{ω | B.bin s ω = 0}` is measurable as soon as the coordinates `B.X i`
are measurable. This is the measurability input behind the union-bound form
`emptyBinEvent_eq_iUnion`. -/
theorem bin_eq_zero_measurableSet (B : Setup Ω) [MeasurableSingletonClass B.S] (hmeas : ∀ i : B.I, Measurable (B.X i))
    (s : B.S) : MeasurableSet {ω : Ω | B.bin s ω = 0} := sorry

/-- The empty-bin event `𝒜` is measurable as soon as the coordinates `B.X i` are measurable. -/
theorem emptyBinEvent_measurable (B : Setup Ω) [MeasurableSingletonClass B.S] (hmeas : ∀ i : B.I, Measurable (B.X i)) :
    MeasurableSet B.emptyBinEvent := sorry

/-- Each coordinate `B.X i` is measurable together with the given measurability of the whole
family; this is the coordinate form of the measurability hypothesis used by the single-bin mass. -/
theorem measurable_of_forall_measurable (B : Setup Ω) (hmeas : ∀ i : B.I, Measurable (B.X i))
    (i : B.I) : Measurable (B.X i) := sorry

/-- Let `n = |I|` and `m = |S| > 0`, with the balls thrown independently and uniformly into the
bins. Then the probability that the fixed bin `s` receives no ball is `((m - 1) / m) ^ n`: each
ball misses `s` with probability `(m - 1) / m`, and the throws are independent. Here
`[MeasurableSingletonClass B.S]` is needed so that a single bin has a well-defined point mass. -/
theorem measureReal_bin_eq_zero (B : Setup Ω) [MeasurableSingletonClass B.S] (s : B.S)
    (hmeas : ∀ i : B.I, Measurable (B.X i)) (huniform : B.IsUniform)
    (hind : iIndepFun B.X B.P) (hm : 0 < Fintype.card B.S) :
    B.P.real {ω : Ω | B.bin s ω = 0} =
      (((Fintype.card B.S : ℝ) - 1) / (Fintype.card B.S : ℝ)) ^ Fintype.card B.I := sorry

/-- Boole's inequality for the empty-bin event: if the coordinates are measurable, independent and
uniform, and there is a bin (`0 < m`), then
`P[𝒜] ≤ m * ((m - 1) / m) ^ |I|`, where `m = |S|`. The right-hand side is the number of bins
times the probability that a fixed bin is empty, hence an upper bound for `P[𝒜]` rather than a
probability itself. -/
theorem emptyBin_prob_compl_le (B : Setup Ω) [MeasurableSingletonClass B.S]
    (hmeas : ∀ i : B.I, Measurable (B.X i)) (huniform : B.IsUniform)
    (hind : iIndepFun B.X B.P) (hm : 0 < Fintype.card B.S) :
    B.P.real B.emptyBinEvent ≤
      (Fintype.card B.S : ℝ) *
        ((((Fintype.card B.S : ℝ) - 1) / (Fintype.card B.S : ℝ)) ^ Fintype.card B.I) := sorry

/-- `Exercise 8.6.8` (book Exercise 8.41). Suppose `n` balls are thrown independently and
uniformly into `m` bins, and `n ≥ m (log m + t)` for some `t ≥ 0`. Then the probability that some
bin is empty is at most `e^{-t}`. In the experiment `B`, the number of balls is
`n := Fintype.card B.I`, the number of bins is `m := Fintype.card B.S > 0`, the measurability of
the coordinates is `hmeas`, and the source condition reads
`m * (Real.log m + t) ≤ n`. -/
theorem emptyBin_prob_le_exp (B : Setup Ω) (t : ℝ) [MeasurableSingletonClass B.S]
    (hmeas : ∀ i : B.I, Measurable (B.X i))
    (hm : 0 < Fintype.card B.S) (huniform : B.IsUniform) (hind : iIndepFun B.X B.P)
    (ht : 0 ≤ t)
    (hn : (Fintype.card B.S : ℝ) * (Real.log (Fintype.card B.S) + t) ≤
      (Fintype.card B.I : ℝ)) :
    B.P.real B.emptyBinEvent ≤ Real.exp (-t) := sorry

end Setup

end BallsAndBins
