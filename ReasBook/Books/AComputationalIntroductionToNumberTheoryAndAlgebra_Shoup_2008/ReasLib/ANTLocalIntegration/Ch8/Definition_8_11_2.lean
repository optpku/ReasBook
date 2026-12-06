/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Probabilities on a countably infinite sample space

As in the finite case (Definition 8.1.1), the source defines a *probability distribution* on a
countably infinite sample space `Ω` (Definition 8.11.1) to be a function `P : Ω → [0, 1]` whose
probabilities sum to `1`, i.e. the non-negative series `∑_{i = 1}^{∞} P (ω_i)` converges to `1` for
an enumeration `ω_i := f(i)` with `f : ℕ+ → Ω` a bijection. Because a non-negative series is
invariant under reordering, the choice of enumeration is irrelevant.

Mathlib already owns this notion for an arbitrary carrier: a probability mass function `PMF Ω` is
a bundled `f : Ω → ℝ≥0∞` with `HasSum f 1`. The companion bridge theorem below records the source's
enumeration-series reading `∑_{i} P (f i) = 1`; invariance under reordering is automatic for the
unconditional `tsum` used there.
-/

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

/-- Companion bridge for the enumeration reading of Definition 8.11.2: for a bijective enumeration
`f : ℕ+ → Ω` of the countably infinite sample space, the non-negative series of probabilities of a
distribution `p : PMF Ω` converges to one, `∑' i : ℕ+, p (f i) = 1`. -/
theorem PMF.sum_apply_enum_eq_one {Ω : Type u} (p : PMF Ω) (f : ℕ+ → Ω)
    (hf : Function.Bijective f) : ∑' i : ℕ+, p (f i) = 1 := sorry

end ProbabilityTheory

section Reuse

/-
Definition 8.11.2. A probability distribution on the countably infinite sample
space `Ω` is the canonical mathlib owner `PMF Ω` (a bundled `Ω → ℝ≥0∞` with total mass one); the
source's `P : Ω → [0, 1]` bound is `PMF.coe_le_one`; `PMF.tsum_coe` and `PMF.hasSum_coe_one` are the
normalization `∑ P = 1`; `PMF.map` with `PMF.map_apply` expresses reindexing along an enumeration;
and `PMF.toMeasure` bridges to the probability-measure layer.
-/
#check @PMF
#check @PMF.tsum_coe
#check @PMF.hasSum_coe_one
#check @PMF.coe_le_one
#check @PMF.instFunLike
#check @PMF.map
#check @PMF.map_apply
#check @PMF.toMeasure

end Reuse
