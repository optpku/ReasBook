/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Real.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_15_ProbCompositeRPBit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_6_RandomBitPrime

/-!
# `γ′(ℓ, k)`: the failure probability of `RP′` with `IsPrime = MR(·, k)` (source §10.3.3)

Source (Shoup, §10.3.3, after Definition 10.3.6): implement `IsPrime(·)` as `MR(·, k)` for an
auxiliary parameter `k`, and define `γ′(ℓ, k)` to be the probability that the output of Algorithm
`RP′` — with this implementation of `IsPrime`, i.e. restarting until the `k`-round Miller–Rabin
test `MR(·, k)` accepts a uniformly drawn `n ∈ {2^(ℓ-1), …, 2^ℓ - 1}` — is composite.

The probability construction is owned by `Ch10.probCompositeRPBit` (uniform candidate draw
together with uniform residues `α ∈ ZMod n` feeding `Ch10.millerRabin n k α`, and the mass of the
composite-output event of the resulting `RP′` output law). This file adds the source's name
`Ch10.gamma'` as a view of that datum, together with the specification, probability-range, and
`RP′`-run bridge companions.
-/

open MeasureTheory

public section

namespace Ch10

/-- Definition 10.3.7: `γ′(ℓ, k)` is the probability that the output of Algorithm `RP′` — with
`IsPrime(·)` implemented as the `k`-round test `MR(·, k)` on uniformly drawn residues — is
composite. The underlying data (uniform candidate draw in `{2^(ℓ-1), …, 2^ℓ - 1}`, uniform
residues, output law, composite-output event) are owned by `Ch10.probCompositeRPBit`. -/
noncomputable def gamma' (l k : ℕ) : ℝ :=
  probCompositeRPBit l k

/-- `γ′(ℓ, k)` is definitionally the project's ℓ-bit Miller–Rabin failure datum
`probCompositeRPBit l k`. -/
theorem gamma'_eq (l k : ℕ) : gamma' l k = probCompositeRPBit l k := sorry

/-- The source meaning of `γ′(ℓ, k)`: it is the real mass of the composite-output event of the
concrete `RP′` output law under `IsPrime = MR(·, k)`. -/
theorem gamma'_eq_compositeOutput_toReal (l k : ℕ) :
    gamma' l k =
      (probCompositeRPBitOutputMeasure l k (probCompositeRPBitOutputComposite l k)).toReal := sorry

/-- `γ′(ℓ, k)` is a probability, hence nonnegative. -/
theorem gamma'_nonneg (l k : ℕ) : 0 ≤ gamma' l k := sorry

/-- `γ′(ℓ, k)` is a probability, hence at most one. -/
theorem gamma'_le_one (l k : ℕ) : gamma' l k ≤ 1 := sorry

/-- Positivity of the denominator `1 - γ′(ℓ, 1)` appearing in the source bounds: if the
single-round failure probability `γ′(ℓ, 1)` lies in `[0, 1)`, then `0 < 1 - γ′(ℓ, 1)`. -/
theorem gamma'_one_sub_pos {l : ℕ} (h0 : 0 ≤ gamma' l 1) (h1 : gamma' l 1 < 1) :
    0 < 1 - gamma' l 1 := sorry

namespace RandomBitPrime

/-- For a run `R` of `RP′` whose composite-output probability is the ℓ-bit datum
`probCompositeRPBit R.l k`, the source's function `γ′(R.l, k)` (with `IsPrime = MR(·, k)`) is the
run's failure probability `R.failProb`. -/
theorem gamma'_eq_failProb {ε : Type u} [MeasurableSpace ε] (R : RandomBitPrime ε) (k : ℕ)
    (h : (R.P R.output_composite).toReal = probCompositeRPBit R.l k) :
    gamma' R.l k = R.failProb := sorry

end RandomBitPrime

end Ch10

end
