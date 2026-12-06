/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_1_Nonzero
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The general one-sided-error primality-test template (source §10.2, Remark 10.1.4)

Source (Shoup, §10.2): several probabilistic primality tests, including Miller–Rabin, share the
following structure. With ZPlus the non-zero residues modulo `n` (`ZMod n`, `millerRabinNonzero n`)
and given a set `Lₙ ⊆ Zₙ⁺` such that

* membership `α ∈ Lₙ` is efficiently decidable;
* if `n` is prime then `Lₙ = Zₙ*` (the units of `ZMod n`);
* if `n` is composite then `|Lₙ| ≤ c·(n-1)` for some constant `c < 1`,

one fixes a repetition parameter `k`, draws `α₁, …, α_k ∈ Zₙ⁺`, and outputs `true` iff
`αᵢ ∈ Lₙ` for all `i`. Remark 10.1.4 states the correctness of this template: it always outputs
`true` for prime `n`, and outputs `true` for composite `n` with probability at most `c ^ k`.

This module owns the reusable template as the bundled `Type`-valued structure
`Ch10.OneSidedPrimalityTest n c`, carrying the set `L` and the constant `c` as explicit data
together with the three source conditions as `Prop` fields. The `k`-round procedure is the
computable `Ch10.OneSidedPrimalityTest.passes`. The explicit sampling procedure of the source is
owned separately: `Ch10.OneSidedPrimalityTest.sampleType k = (Fin k → Zₙ⁺)` for the non-zero
residues `Zₙ⁺ = Ch10.millerRabinNonzero n`, `Ch10.OneSidedPrimalityTest.sampleLaw k` is the
product law of `k` independent uniform draws on ZPlus, `Ch10.OneSidedPrimalityTest.passEvent k` is
the event that `T.passes` outputs `true` on the draw, and
`Ch10.OneSidedPrimalityTest.passProb k` is the measure of that event (with the real bridge
`Ch10.OneSidedPrimalityTest.passProb_toReal`). Concrete tests such as the Fermat set
`Ch10.fermatSet` and the Miller–Rabin set `Ch10.millerRabinSet` are intended instances of this
template; the source-facing correctness clauses live in `Ch10.Remark_10_1_4`.

Only `Prop`-valued specifications are deferred; the set, the constructor data, the `Bool`-valued
procedure, the sample types, the sampling laws and the pass events are explicit, and
`passProb` is a measure of the explicit pass event, not a free-standing real datum.
-/

public section

namespace Ch10

/-- The general one-sided-error primality-test template of Shoup §10.2, specialized to a fixed
modulus `n : ℕ` and error constant `c : ℝ`. It bundles the source's test set `Lₙ ⊆ Zₙ⁺` (`L`)
together with the decision procedure for membership (`hmem`) and the three defining conditions:

* `prime_L`: for prime `n`, `L` is exactly the units `Zₙ*` of `ZMod n` (the source's
  `if n is prime, then Lₙ = Zₙ*`), expressed for non-zero residues via `IsUnit`; on the zero
  residue `prime_L` imposes no condition (the source's `Lₙ` lies in ZPlus, which is
  `Ch10.millerRabinNonzero n` by Definition 10.1.1);
* `composite_card`: for composite `n`, `|L| ≤ c·(n-1)` (the source's
  `if n is composite, |Lₙ| ≤ c(n-1) for some constant c < 1`), with `c < 1` given by `c_lt_one`.

The constant `c` is an explicit parameter (a noncanonical choice), not an ambient typeclass; the
sampled residues and the repetition parameter `k` are kept outside the bundle. -/
structure OneSidedPrimalityTest (n : ℕ) (c : ℝ) where
  /-- The source's test set `Lₙ ⊆ Zₙ⁺`. -/
  L : Set (ZMod n)
  /-- The source's requirement that "there is an efficient algorithm that on input `n` and
  `α ∈ Zₙ⁺`, determines if `α ∈ Lₙ`": membership in `L` is decidable. -/
  hmem : DecidablePred (· ∈ L)
  /-- Accepted residues belong to the nonzero sample space. -/
  hsub : L ⊆ millerRabinNonzero n
  /-- The source's constant `c` satisfies `c < 1`. -/
  c_lt_one : c < 1
  /-- The source's constant `c` satisfies `0 ≤ c` (it bounds a probability). -/
  c_nonneg : 0 ≤ c
  /-- The source's `if n is prime, then Lₙ = Zₙ*`: for prime `n` and every non-zero residue `a`,
  `a ∈ L` if and only if `a` is a unit of `ZMod n`. -/
  prime_L : n.Prime → ∀ a : ZMod n, a ≠ 0 → (a ∈ L ↔ IsUnit a)
  /-- The source's `if n is composite, |Lₙ| ≤ c(n-1)`: for composite `n`, the cardinality of `L`
  is at most `c·(n-1)`. -/
  composite_card : ¬ n.Prime → Nat.card L ≤ c * (n - 1)

variable {n : ℕ} {c : ℝ}

/-- The default decidable membership predicate for a bundled test, derived from its stored
decision procedure `hmem`. This is the canonical companion instance that lets the `k`-round
procedure `passes` decide membership in `T.L`. -/
instance instDecidablePredMemOneSidedPrimalityTest (T : OneSidedPrimalityTest n c) :
    DecidablePred (· ∈ T.L) := T.hmem

/-- Membership specification for the bundled test set: `passes` and downstream statements use this
to read `a ∈ T.L` without unfolding the structure. -/
theorem OneSidedPrimalityTest.mem_L (T : OneSidedPrimalityTest n c) (a : ZMod n) :
    a ∈ T.L ↔ a ∈ T.L :=
  Iff.rfl

/-- The `k`-round procedure of the source §10.2 template: on the repetition parameter `k` and the
`k` sampled residues `αs : Fin k → ZMod n`, output `true` exactly when `αᵢ ∈ L` for every `i`.
This mirrors the deterministic core `Ch10.millerRabin` (`decide (∀ i, αs i ∈ L)`). -/
def OneSidedPrimalityTest.passes (T : OneSidedPrimalityTest n c) (k : ℕ)
    (αs : Fin k → ZMod n) : Bool :=
  decide (∀ i, αs i ∈ T.L)

/-- Verdict specification of the `k`-round procedure: `T.passes k αs` returns `true` if and only
if every sampled residue lies in the test set `L`. -/
theorem OneSidedPrimalityTest.passes_eq_true_iff (T : OneSidedPrimalityTest n c) (k : ℕ)
    (αs : Fin k → ZMod n) :
    T.passes k αs = true ↔ ∀ i, αs i ∈ T.L :=
  sorry

/-- The finite sample space of the `k`-round procedure: the sampled residues `α₁, …, α_k` of the
source §10.2 template, drawn independently and uniformly from the non-zero residues
`Zₙ⁺ = {α : ZMod n // α ≠ 0}`, i.e. the product type `Fin k → Zₙ⁺`. -/
abbrev OneSidedPrimalityTest.sampleType (_T : OneSidedPrimalityTest n c) (k : ℕ) : Type :=
  Fin k → {α : ZMod n // α ≠ 0}

/-- Non-emptiness of the source's sample space `Zₙ⁺ = {a : ZMod n // a ≠ 0}` in the source range
`2 ≤ n`: the residue `n - 1` is non-zero modulo `n`, witnessed by its residue representative
`n - 1` lying in `[1, n)`. This is the named provider of the `Nonempty` argument required by
`PMF.uniformOfFintype` in `oneSidedChanceMap`. -/
theorem nonempty_subtype_ne_zero (n : ℕ) [NeZero n] (hne : 2 ≤ n) :
    Nonempty {a : ZMod n // a ≠ 0} :=
  ⟨⟨(n - 1 : ℕ), by
    intro hzero
    have hlt : n - 1 < n := by omega
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt] at hval
    omega⟩⟩

/-- The `k`-th independent uniform draw of the source §10.2 template: the uniform probability law
on `Zₙ⁺ = {a : ZMod n // a ≠ 0}`, with mass `1/|Zₙ⁺|` at each non-zero residue. It is the
canonical finite uniform law `PMF.uniformOfFintype`; the type ZPlus is nonempty in the source's
range `n ≥ 2`, carried as the explicit side condition `hne : 2 ≤ n` via the named provider
`nonempty_subtype_ne_zero`. -/
noncomputable def oneSidedChanceMap (n : ℕ) [NeZero n] (hne : 2 ≤ n) :
    PMF {a : ZMod n // a ≠ 0} :=
  have : Nonempty {a : ZMod n // a ≠ 0} := nonempty_subtype_ne_zero n hne
  PMF.uniformOfFintype {a : ZMod n // a ≠ 0}

/-- The sampling law of the `k`-round procedure: the product measure of `k` independent uniform
draws on ZPlus (the source's `α₁, …, α_k ∈ Zₙ⁺`, chosen independently and uniformly). -/
noncomputable def OneSidedPrimalityTest.sampleLaw (T : OneSidedPrimalityTest n c) (k : ℕ)
    [NeZero n] (hne : 2 ≤ n) : MeasureTheory.Measure (T.sampleType k) :=
  MeasureTheory.Measure.pi fun _ : Fin k => (oneSidedChanceMap n hne).toMeasure

/-- The pass event of the `k`-round procedure: the draw `αs` makes `T.passes` output `true`, i.e.
every drawn residue lies in the test set `L`. -/
def OneSidedPrimalityTest.passEvent (T : OneSidedPrimalityTest n c) (k : ℕ) :
    Set (Fin k → {a : ZMod n // a ≠ 0}) :=
  {αs | T.passes k (fun i ↦ (αs i).1) = true}

/-- The pass probability of the `k`-round procedure on a composite input: the probability that the
algorithm of §10.2 outputs `true`, i.e. the sampling law of `k` independent uniform draws on ZPlus
applied to the pass event. -/
noncomputable def OneSidedPrimalityTest.passProb
    (T : OneSidedPrimalityTest n c) (k : ℕ) [NeZero n] (hne : 2 ≤ n) :
    ENNReal :=
  T.sampleLaw k hne (T.passEvent k)

/-- Membership specification of the pass event: a draw `αs : Fin k → ZPlus` is in `T.passEvent k`
if and only if every drawn residue lies in the test set `L`. -/
theorem OneSidedPrimalityTest.mem_passEvent_iff (T : OneSidedPrimalityTest n c) (k : ℕ)
    (αs : Fin k → {a : ZMod n // a ≠ 0}) :
    αs ∈ T.passEvent k ↔ ∀ i, (αs i).1 ∈ T.L :=
  sorry

/-- The failure event of the `k`-round procedure: the draw makes the algorithm output `false`,
i.e. some drawn residue lies outside the test set `T.L`. This is the source's "output is wrong"
event; it is a pure function of the test set `T.L`, so it takes no primality hypothesis. -/
def OneSidedPrimalityTest.failEvent (T : OneSidedPrimalityTest n c) (k : ℕ) :
    Set (Fin k → {a : ZMod n // a ≠ 0}) :=
  {αs | T.passes k (fun i ↦ (αs i).1) = false}

/-- Membership specification of the failure event: a draw is a failure exactly when some drawn
residue lies outside the test set `T.L` (equivalently, when `T.passes` outputs `false`). -/
theorem OneSidedPrimalityTest.mem_failEvent_iff (T : OneSidedPrimalityTest n c) (k : ℕ)
    (αs : Fin k → {a : ZMod n // a ≠ 0}) :
    αs ∈ T.failEvent k ↔ ∃ i, (αs i).1 ∉ T.L :=
  sorry

/-- The failure probability of the `k`-round procedure: the `T.sampleLaw`-measure of the failure
event `T.failEvent k`, i.e. the source's probability that the output is wrong, provided
`T.sampleLaw` is a probability law. Defined directly as an event measure rather than as
`1 - passProb`, which is not valid in `ℝ≥0∞`. -/
noncomputable def OneSidedPrimalityTest.failProb (T : OneSidedPrimalityTest n c)
    (k : ℕ) [NeZero n] (hne : 2 ≤ n) : ENNReal :=
  T.sampleLaw k hne (T.failEvent k)

/-- The complement of the real pass probability of the `k`-round procedure:
`1 - (T.passProb k hne).toReal`. For the normalized sampling law this is the real form of the
source's "probability that the output is wrong"; see `OneSidedPrimalityTest.sampleLaw_univ` for the
normalization and `OneSidedPrimalityTest.failProb_toReal_eq` for the identification with the
failure-event measure. -/
noncomputable def OneSidedPrimalityTest.errProb (T : OneSidedPrimalityTest n c) (k : ℕ)
    [NeZero n] (hne : 2 ≤ n) : ℝ :=
  1 - (T.passProb k hne).toReal

/-- The sampling law of the `k`-round procedure (`T.sampleLaw k hne`, the product measure of `k`
independent uniform draws on `Zₙ⁺`) is a probability law: the uniform law `oneSidedChanceMap n
hne` is a `PMF.toMeasure`, hence `IsProbabilityMeasure`, and `Measure.pi` preserves that. This is
the normalization `T.sampleLaw k hne Set.univ = 1` used in the source's "probability that the
output is wrong". -/
theorem OneSidedPrimalityTest.sampleLaw_univ (T : OneSidedPrimalityTest n c) (k : ℕ)
    [NeZero n] (hne : 2 ≤ n) : T.sampleLaw k hne Set.univ = 1 :=
  sorry

/-- Complement bridge for the failure probability: the `T.sampleLaw`-measure of the failure event
equals the real error probability `T.errProb k hne`, provided the finiteness of the pass
probability (`hfin : T.passProb k hne ≠ ⊤`) is given, so that `ℝ≥0∞` subtraction is legitimate.
The normalization is derived from `OneSidedPrimalityTest.sampleLaw_univ`. -/
theorem OneSidedPrimalityTest.failProb_toReal_eq (T : OneSidedPrimalityTest n c) (k : ℕ)
    [NeZero n] (hne : 2 ≤ n) (hfin : T.passProb k hne ≠ ⊤) :
    (T.failProb k hne).toReal = T.errProb k hne :=
  sorry

/-- The single-coordinate pass predicate of the source §10.2 template: one draw `a ∈ Zₙ⁺` passes
when it lies in the test set `L`. This is the `k = 1` special case of `OneSidedPrimalityTest.passes`
and the atom of the pass probability. -/
def OneSidedPrimalityTest.passesOnce (T : OneSidedPrimalityTest n c)
    (a : {α : ZMod n // α ≠ 0}) : Bool :=
  decide (a.1 ∈ T.L)

/-- Verdict specification of the single-coordinate pass predicate: one draw passes exactly when it
lies in the test set `L`. -/
theorem OneSidedPrimalityTest.passesOnce_eq_true_iff (T : OneSidedPrimalityTest n c)
    (a : {α : ZMod n // α ≠ 0}) :
    T.passesOnce a = true ↔ a.1 ∈ T.L :=
  sorry

/-- The single-coordinate pass probability of the source §10.2 template: the uniform law
`oneSidedChanceMap n hne` of one draw from ZPlus applied to the pass event `{a | a.1 ∈ T.L}`.
For composite `n` the source's `|Lₙ| ≤ c·(n-1)` bounds this by `c`. -/
noncomputable def OneSidedPrimalityTest.passChance
    (T : OneSidedPrimalityTest n c) [NeZero n] (hne : 2 ≤ n) : ENNReal :=
  (oneSidedChanceMap n hne).toMeasure {a : {α : ZMod n // α ≠ 0} | a.1 ∈ T.L}

/-- The single-coordinate view of the pass event: the constant draw `fun _ ↦ a` in the one-round
pass event `T.passEvent 1` if and only if the single draw `a` passes `T.passesOnce`. -/
theorem OneSidedPrimalityTest.passes_once_iff (T : OneSidedPrimalityTest n c)
    (a : {α : ZMod n // α ≠ 0}) :
    (fun _ : Fin 1 ↦ a) ∈ T.passEvent 1 ↔ T.passesOnce a = true :=
  sorry

/-- The product law of the `k`-round sampling: `T.sampleLaw k hne` is the product of the `k`
single-coordinate uniform laws, so the measure of a product of coordinate sets is the product of
their `oneSidedChanceMap` measures (mathlib `Measure.pi_pi`). -/
theorem OneSidedPrimalityTest.sampleLaw_pi (T : OneSidedPrimalityTest n c) (k : ℕ)
    [NeZero n] (hne : 2 ≤ n) (s : Fin k → Set {a : ZMod n // a ≠ 0}) :
    T.sampleLaw k hne (Set.univ.pi s) = ∏ i, (oneSidedChanceMap n hne).toMeasure (s i) :=
  sorry

/-- The pass probability of the `k`-round procedure is the `k`-th power of the single-coordinate
pass probability: the source's "`k` independent uniform draws" make the pass events in distinct
coordinates independent, so `T.passProb k hne = (T.passChance hne) ^ k`. -/
theorem OneSidedPrimalityTest.passProb_eq_pow_passChance (T : OneSidedPrimalityTest n c) (k : ℕ)
    [NeZero n] (hne : 2 ≤ n) :
    T.passProb k hne = T.passChance hne ^ k :=
  sorry

/-- The single-coordinate pass probability bound: for composite `n`, the source's cardinality
condition `|Lₙ| ≤ c·(n-1)` together with `|Zₙ⁺| = n - 1` gives
`T.passChance hne ≤ ENNReal.ofReal c`, since the uniform law gives each of the `n - 1` residues
mass `1/(n-1)`. -/
theorem OneSidedPrimalityTest.passChance_le_of_card (T : OneSidedPrimalityTest n c)
    (hn : ¬ n.Prime) [NeZero n] (hne : 2 ≤ n) :
    T.passChance hne ≤ ENNReal.ofReal c :=
  sorry

end Ch10
