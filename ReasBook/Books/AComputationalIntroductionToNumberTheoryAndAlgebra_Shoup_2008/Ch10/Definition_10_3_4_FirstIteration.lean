/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_5_1_RPSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_5_Rough
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The §10.3.4 first-iteration observables `K₁`, `D₁` and the expected round count `E[K₁]`

Source (Shoup, §10.3, Definition 10.3.4): assuming `IsPrime(·)` is implemented as
`MRS(·, k, s)`, the first iteration of the main loop of Algorithm RP is analysed through the random
variables `N₁` (the value of `n`), `K₁` (the number of Miller–Rabin tests actually performed) and
`Z₁` (the running time), together with the event `C₁` that `N₁` is composite and the event `D₁` that
`N₁` passes the trial division check. The random variables `N₁`, `C₁` and `Z₁` are inherited from
`Ch9.RPSetup` and are not re-owned here; this module owns the genuinely new observables:

* `millerRabinRounds k n αs`, the round count `K₁`, the number of Miller–Rabin rounds actually
  performed on a candidate `n` with the `k` sampled residues `αs`, never exceeding `k`;
* `passesTrialDivision s n`, the event `D₁`, that a candidate `n` is divisible by no prime `p ≤ s`;
* `expectedMRRounds S k s αs`, the expected round count `E[K₁]` as the `S.P`-integral of the round
  count, for the round count `k` and trial-division bound `s` of `MRS(·, k, s)`.

The concrete observables `millerRabinRounds` and `passesTrialDivision` are explicit data (a `ℕ`
and a `Prop`); only the `Prop`-valued specification lemmas and the `_spec` bridge of `E[K₁]` to the
`RPSetup` execution measure are deferred.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

public section

universe u

namespace Ch10

/-- A Miller–Rabin round `j < k` rejects the candidate `n` when the sampled residue `αs j` does not
lie in the source's set `L′ₙ = millerRabinSet n`. `MRS(·, k, s)` performs its rounds in order and
stops at the first rejecting round, so this rejection index is the data on which `K₁` depends. -/
def MRRejected (k n : ℕ) (αs : Fin k → ZMod n) (j : ℕ) : Prop :=
  ∃ hj : j < k, αs ⟨j, hj⟩ ∉ millerRabinSet n

/-- Decidability of round rejection: for a bounded index `j`, `MRRejected k n αs j` is the finite
membership test `αs j ∉ L′ₙ` together with the bound `j < k`. -/
instance instDecidableMRRejected (k n : ℕ) (αs : Fin k → ZMod n) (j : ℕ) :
    Decidable (MRRejected k n αs j) :=
  inferInstanceAs (Decidable (∃ _hj : j < k, αs ⟨j, _hj⟩ ∉ millerRabinSet n))

/-- `K₁`, the number of Miller–Rabin tests actually performed during the first iteration of
Algorithm RP, with `IsPrime(·)` implemented as `MRS(·, k, s)`: on a candidate `n` with sampled
residues `αs`, this is the index of the first round that rejects, counted inclusive, or `k` if no
round rejects. It therefore never exceeds `k` (`millerRabinRounds_le`), and the search runs only
over the `k` sampled residues. -/
noncomputable def millerRabinRounds (k n : ℕ) (αs : Fin k → ZMod n) : ℕ :=
  match (List.finRange k).find? (fun j : Fin k ↦ decide (αs j ∉ millerRabinSet n)) with
  | some j => j.val + 1
  | none => k

/-- Unfolding of `K₁` at the first rejecting round: `K₁` is one more than the index of the first
sampled residue outside `L′ₙ = millerRabinSet n`, and is `k` when every round passes. -/
theorem millerRabinRounds_apply (k n : ℕ) (αs : Fin k → ZMod n) :
    millerRabinRounds k n αs =
      match (List.finRange k).find? (fun j : Fin k ↦ decide (αs j ∉ millerRabinSet n)) with
      | some j => j.val + 1
      | none => k :=
  sorry

/-- `K₁` equals `j + 1` exactly when the sampled residue `αs j` is rejected. -/
theorem millerRabinRounds_eq_succ_iff (k n : ℕ) (αs : Fin k → ZMod n) (j : Fin k) :
    millerRabinRounds k n αs = j.val + 1 ↔ αs j ∉ millerRabinSet n :=
  sorry

/-- `K₁` never exceeds the round count `k` used by `MRS(·, k, s)`: the number of Miller–Rabin
rounds actually performed lies in `{0, …, k}`. -/
theorem millerRabinRounds_le (k n : ℕ) (αs : Fin k → ZMod n) :
    millerRabinRounds k n αs ≤ k :=
  sorry

/-- Characterization of `K₁` by the first rejecting round: `K₁ = j + 1` exactly when round `j`
rejects and every earlier round passes. This records the source's "number of Miller–Rabin tests
actually performed" without losing the rejection index. -/
theorem millerRabinRounds_eq_iff (k n : ℕ) (αs : Fin k → ZMod n) (j : ℕ) (hj : j < k) :
    millerRabinRounds k n αs = j + 1 ↔
      MRRejected k n αs j ∧ ∀ i, i < j → ¬ MRRejected k n αs i :=
  sorry

/-- `K₁` equals `k` exactly when every one of the `k` sampled residues passes the Miller–Rabin
test, i.e. when no round rejects. -/
theorem millerRabinRounds_eq_rounds_iff (k n : ℕ) (αs : Fin k → ZMod n) :
    millerRabinRounds k n αs = k ↔ ∀ j : ℕ, ¬ MRRejected k n αs j :=
  sorry

/-- The event `D₁` of Definition 10.3.4: the first-iteration value `N₁` passes the trial division
check against the Miller–Rabin bound `s`, i.e. `n` admits no prime divisor `p ≤ s`. This is the
existing `Ch10.IsRough` predicate read at the integer bound `s`, so it transports directly to the
§10.3 trial-division owners; `passesTrialDivision_iff` records that characterization. -/
def passesTrialDivision (s n : ℕ) : Prop :=
  ∀ p ∈ Nat.primesLE s, Nat.Prime p → ¬ p ∣ n

/-- `D₁` is decidable: whether `n` passes the trial division by the primes `p ≤ s` is a finite check
over `Nat.primesLE s`, mirroring the decidability instance of `Ch10.IsRough`. -/
instance instDecidablePassesTrialDivision (s n : ℕ) : Decidable (passesTrialDivision s n) :=
  inferInstanceAs (Decidable (∀ p ∈ Nat.primesLE s, Nat.Prime p → ¬ p ∣ n))

/-- Characterization of `D₁`: a candidate `n` passes the trial division check against the bound
`s` if and only if no prime `p ≤ s` divides `n`. -/
theorem passesTrialDivision_iff (s n : ℕ) :
    passesTrialDivision s n ↔ ∀ p, Nat.Prime p → p ≤ s → ¬ p ∣ n :=
  sorry

/-- Bridge from the event `D₁` to the rough-number owner: for a positive candidate `n`, passing the
trial division check against the bound `s` is exactly `n` being `s`-rough. This lets the §10.3 sieve
estimates on `Ch10.IsRough`/`Ch10.roughCount` compose with `D₁`. -/
theorem passesTrialDivision_iff_isRough {s n : ℕ} (hn : n ≠ 0) :
    passesTrialDivision s n ↔ IsRough s n :=
  sorry

/-- The expected number of Miller–Rabin rounds `E[K₁]` performed during the first iteration of
Algorithm RP on a run `S` of the source setup, with round count `k` and trial-division bound `s`.
It is the expectation `∫ K₁ ∂P` of the `ℕ`-valued round count of `millerRabinRounds` under the
execution measure `S.P`, read as a real number. The trial-division bound `s` of `MRS(·, k, s)` is an
explicit parameter: it fixes the first iteration being analysed and the events `D₁`, `C₁` that
scope the bound on `E[K₁]`. The enumeration `αs` of the sampled residues is an explicit parameter,
as in Proposition 10.3.7; the source gives no closed form for `E[K₁]` beyond the estimates
`expectedMRRounds_bound` and `expectedMRRounds_isBigO`. -/
noncomputable def expectedMRRounds {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)) : ℝ :=
  ∫ ω, (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ) ∂S.P

/-- Unfolding of `E[K₁]`: it is the expectation of the `ℕ`-valued round count `K₁` of
`MRS(·, k, s)` under the execution measure of the first iteration of Algorithm RP. -/
theorem expectedMRRounds_apply {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)) :
    expectedMRRounds S k s αs = ∫ ω, (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ) ∂S.P :=
  sorry

/-- The expected number of Miller–Rabin rounds is nonnegative: it is the expectation of the
`ℕ`-valued round count `K₁`. -/
theorem expectedMRRounds_nonneg {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)) : 0 ≤ expectedMRRounds S k s αs :=
  sorry

/-- Spec bridge for `E[K₁]`: the expected round count of `MRS(·, k, s)` during the first iteration
of Algorithm RP is the expectation `∫⁻ ω, K₁ ω ∂P` of the Miller–Rabin round count `K₁` under the
execution measure `P`, read as a real number, with `K₁` read through the enumerated residues `αs`. -/
theorem expectedMRRounds_spec {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)) :
    expectedMRRounds S k s αs =
      ((∫⁻ ω, (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ≥0∞) ∂S.P).toReal) :=
  sorry

/-- `D₁` read on the first-iteration run `S`: the value `N₁ ω` passes the trial division check
against the bound `s`. This is the event `firstIterationTrialDivisionEvent` used in
`Ch10.Proposition_10_3_7`, restated here so that the bound on `E[K₁]` can be stated against the
owner `Ch10.expectedMRRounds` without a reverse import. -/
def firstIterationTrialDivisionEvent {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (s : ℕ)
    : Set Ω :=
  {ω | passesTrialDivision s (S.N₁ ω)}

/-- The event `D₁` on the run `S` is the event where `N₁` passes trial division against `s`. -/
theorem mem_firstIterationTrialDivisionEvent {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω)
    (s : ℕ) (ω : Ω) :
    ω ∈ firstIterationTrialDivisionEvent S s ↔ passesTrialDivision s (S.N₁ ω) :=
  sorry

/-- The source hypotheses of the §10.3 round-count argument, at the surface of
`Ch10.expectedMRRounds`: a composite candidate rejected by trial division is never subjected to a
Miller–Rabin test (`K₁ = 0` on `C₁ ∩ D̄₁`), and `E[K₁ | C₁ ∩ D₁] ≤ 4/3`, the `MRS` bound of
§10.3.2. These are exactly the fields of the source's round-count setup used by the bound
`E[K₁] ≤ 4/3 · P[D₁] + k · P[C̄₁]`. -/
structure FirstIterationRoundHypotheses {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω)
    (k s : ℕ) where
  /-- The sampled residues through which `K₁` is evaluated. -/
  αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)
  /-- Source hypothesis: a composite candidate rejected by trial division is never subjected to a
  Miller–Rabin test, so `K₁ = 0` on `C₁ ∩ D̄₁`. -/
  rounds_failed_division_zero : ∀ ω, ω ∈ S.C₁ → ω ∉ firstIterationTrialDivisionEvent S s →
    (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ) = 0
  /-- The source's estimate `E[K₁ | C₁ ∩ D₁] ≤ 4/3`. -/
  cond_composite_division_le :
    ∫ ω, (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ) ∂ProbabilityTheory.cond S.P (S.C₁ ∩
      firstIterationTrialDivisionEvent S s) ≤ 4 / 3

/-- The finite partition `(C₁ ∩ D₁, C₁ ∩ D̄₁, C̄₁)` of the sample space used for the law of total
expectation in Definition 10.3.4, indexed so that cell `0` is `C₁ ∩ D₁`, cell `1` is
`C₁ ∩ D̄₁` and cell `2` is `C̄₁`. This is the concrete partitioning data of the source
decomposition of `E[K₁]`. -/
def firstIterationPartition {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (s : ℕ) (i : Fin 3)
    : Set Ω :=
  match i with
  | ⟨0, _⟩ => S.C₁ ∩ firstIterationTrialDivisionEvent S s
  | ⟨1, _⟩ => S.C₁ ∩ (firstIterationTrialDivisionEvent S s)ᶜ
  | _ => S.C₁ᶜ

/-- The cells of the Definition 10.3.4 partition: `C₁ ∩ D₁`, `C₁ ∩ D̄₁` and `C̄₁`. -/
theorem firstIterationPartition_apply {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (s : ℕ) :
    firstIterationPartition S s ⟨0, by decide⟩ = S.C₁ ∩ firstIterationTrialDivisionEvent S s ∧
      firstIterationPartition S s ⟨1, by decide⟩ =
        S.C₁ ∩ (firstIterationTrialDivisionEvent S s)ᶜ ∧
      firstIterationPartition S s ⟨2, by decide⟩ = S.C₁ᶜ :=
  sorry

/-- The Definition 10.3.4 cells pairwise disjointly cover the sample space. -/
theorem firstIterationPartition_pairwiseDisjoint_univ_cover {Ω : Type u} [MeasurableSpace Ω]
    (S : RPSetup Ω) (s : ℕ) :
    Pairwise (fun i j => Disjoint (firstIterationPartition S s i) (firstIterationPartition S s j)) ∧
      (⋃ i, firstIterationPartition S s i) = Set.univ :=
  sorry

/-- The bound on `E[K₁]` stated at the surface `Ch10.expectedMRRounds`: under the source's
first-iteration round-count hypotheses `h`,
`E[K₁] ≤ 4/3 · P[C₁ ∩ D₁] + k · P[C̄₁]` for `K₁` read through the setup residues `h.αs`, where
`D₁` is the trial-division-passing event and `C₁` the composite event of the run. Weakening
`P[C₁ ∩ D₁] ≤ P[D₁]` gives the source form `E[K₁] ≤ 4/3 · P[D₁] + k · P[C̄₁]`
(`expectedMRRounds_le_prob_trialDivision`). -/
theorem expectedMRRounds_le_prob {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) (k s : ℕ)
    (h : FirstIterationRoundHypotheses S k s) :
    (∫ ω, (millerRabinRounds k (S.N₁ ω) (h.αs ω) : ℝ) ∂S.P) ≤
      4 / 3 * (S.P (S.C₁ ∩ firstIterationTrialDivisionEvent S s)).toReal +
        (k : ℝ) * (S.P S.C₁ᶜ).toReal :=
  sorry

/-- The source's displayed form of the bound on `E[K₁]`:
`E[K₁] ≤ 4/3 · P[D₁] + k · P[C̄₁]`, obtained from `expectedMRRounds_le_prob` by
`P[C₁ ∩ D₁] ≤ P[D₁]`. -/
theorem expectedMRRounds_le_prob_trialDivision {Ω : Type u} [MeasurableSpace Ω]
    (S : RPSetup Ω) (k s : ℕ) (h : FirstIterationRoundHypotheses S k s) :
    (∫ ω, (millerRabinRounds k (S.N₁ ω) (h.αs ω) : ℝ) ∂S.P) ≤
      4 / 3 * (S.P (firstIterationTrialDivisionEvent S s)).toReal +
        (k : ℝ) * (S.P S.C₁ᶜ).toReal :=
  sorry

/-- The nonnegative quantity `(4/3 · P[C₁ ∩ D₁] + k · P[C̄₁])` bounding `E[K₁]` in
`expectedMRRounds_le_prob` tends to `0` as the input bit length `ℓ → ∞`: both probabilities decay
like `1/len(s)` and `1/ℓ` by (10.9) and Chebyshev's theorem, so the bound `E[K₁] = O(1/len(s) + k/ℓ)`
of (10.11) is not the trivial consequence of a fixed constant bound. -/
theorem expectedMRRounds_bound_tendsto_zero {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω)
    (k s : ℕ) (h : FirstIterationRoundHypotheses S k s) :
    Filter.Tendsto
      (fun _ : ℝ ↦
        4 / 3 * (S.P (S.C₁ ∩ firstIterationTrialDivisionEvent S s)).toReal +
          (k : ℝ) * (S.P S.C₁ᶜ).toReal)
      Filter.atTop (nhds 0) :=
  sorry

end Ch10

end
