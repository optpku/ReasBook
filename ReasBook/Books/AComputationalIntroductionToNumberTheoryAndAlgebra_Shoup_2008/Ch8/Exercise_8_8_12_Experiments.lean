/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# The three two-stage experiments of Exercise 8.8.12

The source describes three random experiments on a large integer `m`:

* (X₁, Y₁): `X₁` uniform on `{1, …, m}`, then `Y₁` uniform on `{1, …, X₁}`;
* (X₂, Y₂): `X₂` uniform on `{2, …, m}`, then `Y₂` uniform on `{1, …, X₂}`;
* (X₃, Y₃): `X₃` uniform on `{2, …, m}`, then `Y₃` uniform on `{2, …, X₃}`.

Each experiment is a first-class non-Prop datum, the joint law `PMF (ℕ × ℕ)` of `(Xᵢ, Yᵢ)`. It is
built from the canonical finite uniform law `PMF.uniformOfFinset` on `Finset.Icc a b` and the
canonical monadic two-stage sampler `PMF.bind`: the second stage is a `PMF` depending on the
realized first-stage value `x`, pushed through `y ↦ (x, y)`. The support companions give the finite
joint index sets used by the statistical-distance estimates.
-/

open scoped ENNReal

public section

namespace ProbabilityTheory

namespace PMF

/-- The joint finite range of a two-stage experiment with first stage `{a, …, m}` and second stage
`{c, …, x}`: all pairs `(x, y)` with `x ∈ {a, …, m}` and `y ∈ {c, …, x}`. This is the concrete
finite carrier of the joint law. -/
def twoStageSupport (a c m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc a m).biUnion fun x ↦ (Finset.Icc c x).image fun y ↦ (x, y)

/-- Membership in the two-stage joint range: `(x, y)` occurs iff `x ∈ {a, …, m}` and
`y ∈ {c, …, x}`. -/
theorem mem_twoStageSupport {a c m x y : ℕ} :
    (x, y) ∈ twoStageSupport a c m ↔ x ∈ Finset.Icc a m ∧ y ∈ Finset.Icc c x :=
  sorry

/-- The first stage of a two-stage experiment: the uniform law on `{a, …, m}`. -/
noncomputable def firstStage (a m : ℕ) (ham : a ≤ m) : PMF ℕ :=
  PMF.uniformOfFinset (Finset.Icc a m) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, ham⟩⟩

/-- The second stage of a two-stage experiment after the first-stage value `x`: the uniform law on
the dependent interval `{c, …, x}`, valid for `c ≤ x`. -/
noncomputable def secondStage (c x : ℕ) (hcx : c ≤ x) : PMF (ℕ × ℕ) :=
  (PMF.uniformOfFinset (Finset.Icc c x) ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcx⟩⟩).map
    fun y ↦ (x, y)

/-- The two-stage sampler: draw `x` uniformly from `{a, …, m}`, then draw `y` uniformly from the
dependent interval `{c, …, x}`, returning the pair `(x, y)`. The second-stage range genuinely
depends on the realized `x ∈ {a, …, m}`; `hc : c ≤ a` and `hm : a ≤ m` are the source's side
conditions. Both stages are uniform laws on explicit nonempty finite sets, so the joint law is
concrete data. -/
noncomputable def twoStageExperiment (a c m : ℕ) (_hca : c ≤ a) (ham : a ≤ m) : PMF (ℕ × ℕ) :=
  (firstStage a m ham).bind fun x ↦
    if hx : c ≤ x then secondStage c x hx else PMF.pure (x, c)

/-- The support of the two-stage sampler is contained in its concrete joint finite range
`twoStageSupport a c m`. -/
theorem twoStageExperiment_support_subset (a c m : ℕ) (hca : c ≤ a) (ham : a ≤ m) :
    (PMF.twoStageExperiment a c m hca ham).support ⊆ ↑(twoStageSupport a c m) :=
  sorry

/-- The first experiment `(X₁, Y₁)`: `X₁` uniform on `{1, …, m}` and then `Y₁` uniform on
`{1, …, X₁}`, for `m ≥ 1`. -/
noncomputable def firstExperiment (m : ℕ) (hm : 1 ≤ m) : PMF (ℕ × ℕ) :=
  PMF.twoStageExperiment 1 1 m (Nat.le_refl 1) hm

/-- The second experiment `(X₂, Y₂)`: `X₂` uniform on `{2, …, m}` and then `Y₂` uniform on
`{1, …, X₂}`, for `m ≥ 2`. -/
noncomputable def secondExperiment (m : ℕ) (hm : 2 ≤ m) : PMF (ℕ × ℕ) :=
  PMF.twoStageExperiment 2 1 m (by decide) hm

/-- The third experiment `(X₃, Y₃)`: `X₃` uniform on `{2, …, m}` and then `Y₃` uniform on
`{2, …, X₃}`, for `m ≥ 2`. -/
noncomputable def thirdExperiment (m : ℕ) (hm : 2 ≤ m) : PMF (ℕ × ℕ) :=
  PMF.twoStageExperiment 2 2 m (Nat.le_refl 2) hm

end PMF

end ProbabilityTheory
