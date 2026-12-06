/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw

/-!
# The uniform sampler `y ← T` of §9.3

Notation 9.3.5 of the source fixes the notation `y ← {m₁, …, m₂}` for the execution of an
algorithm whose output is uniformly distributed over the integer interval `{m₁, …, m₂}`, obtained
from Algorithm RN of §9.2 by adding an appropriate offset to RN's output (which is uniform on
`{0, …, m - 1}`). The source immediately generalizes this to `y ← T` for any finite, non-empty
set `T` carrying an efficient algorithm with uniformly distributed output.

This module owns the reusable formalization of that object: the bundled structure
`UniformSampler Ω`, an ambient random variable `generator : Ω → Y` together with the finite
non-empty `support` set over which its law is uniform. The law itself is anchored on mathlib's
`PMF.uniformOfFinset`, so the owner is compatible with the canonical `PMF`/`uniformOn`
interfaces. The concrete data (`generator`, `support`, the execution measure `P`) is explicit;
the only deferred content is the `Prop`-valued uniformity law and the accompanying specification
lemmas.

The source-facing interval specialization lives in `UniformSampler.interval`; the target file
`Ch9/Notation_9_3_5.lean` imports this module and keeps the labeled entry.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

universe u v

/-- A uniform sampler over an ambient sample space `Ω` with execution measure `P`: the
formalization of the source's `y ← T`, "the execution of an algorithm whose output is uniformly
distributed over a finite, non-empty set". The owner bundles the random variable `generator`
(one execution of the algorithm), the finite non-empty `support : Set Y` over which it is
uniform, and the `Prop`-valued law `isUniform` that `generator` has the uniform distribution on
`support`, anchored on `PMF.uniformOfFinset`. -/
structure UniformSampler (Ω : Type u) [MeasurableSpace Ω] where
  /-- The output type `Y` of the sampler, i.e. the type of the sampled value `y`. -/
  Y : Type v
  /-- The measurable structure on the output type `Y`. -/
  [measurableSpaceY : MeasurableSpace Y]
  /-- The execution probability measure `P` on the sample space `Ω`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The support of the sampler: the finite, non-empty set `T` over which the output is
  uniformly distributed. -/
  support : Set Y
  /-- The support `T` is finite, as the source requires. -/
  support_finite : support.Finite
  /-- The support `T` is non-empty, as the source requires. -/
  support_nonempty : support.Nonempty
  /-- The generator: one execution of the algorithm, returning the sampled value `generator ω`. -/
  generator : Ω → Y
  /-- The uniformity law: under `P`, the generator has the uniform distribution on `support`,
  i.e. the law `PMF.uniformOfFinset` of the source's finite non-empty output set `T`. -/
  isUniform : HasLaw generator
    (PMF.uniformOfFinset support_finite.toFinset
      (support_finite.toFinset_nonempty.mpr support_nonempty)).toMeasure P

attribute [instance] UniformSampler.measurableSpaceY
attribute [instance] UniformSampler.isProbabilityMeasure

namespace UniformSampler

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The uniform distribution carried by a sampler: mathlib's `PMF.uniformOfFinset` on the
sampler's finite non-empty support, i.e. the source's uniform law on `T`. -/
noncomputable def toPMF (S : UniformSampler Ω) : PMF S.Y :=
  PMF.uniformOfFinset S.support_finite.toFinset
    (S.support_finite.toFinset_nonempty.mpr S.support_nonempty)

/-- The uniformity law of a sampler in `PMF` form: under `P`, the generator has the law
`toPMF`, the uniform distribution on the support. -/
theorem hasLaw_toPMF (S : UniformSampler Ω) : HasLaw S.generator S.toPMF.toMeasure S.P :=
  S.isUniform

/-- Bridge to the canonical mathlib probability interface: pushing the execution measure `P`
forward along the generator gives exactly the uniform distribution on the support,
`P.map generator = (PMF.uniformOfFinset …).toMeasure`. -/
theorem map_generator_eq_toPMF (S : UniformSampler Ω) :
    S.P.map S.generator = S.toPMF.toMeasure := S.isUniform.map_eq

/-- The support of a sampler `y ← T` is a set of sample points of its finite output finset: a
point `t` lies in the support exactly when it is a member of the underlying finite support
finset `T.toFinset`, the finite carrier of the uniform law. -/
theorem mem_support_iff (S : UniformSampler Ω) (t : S.Y) :
    t ∈ S.support ↔ t ∈ S.support_finite.toFinset :=
  (S.support_finite.mem_toFinset).symm

/-- A sampler with this law lies in its finite support almost surely. The law
does not constrain its values on null outcomes. -/
theorem generator_mem_support (S : UniformSampler Ω) [MeasurableSingletonClass S.Y] :
    ∀ᵐ ω ∂S.P, S.generator ω ∈ S.support := sorry

/-- The collective mass of a sampler's execution measure is one, inherited from `P` being a
probability measure. -/
theorem P_univ (S : UniformSampler Ω) : S.P Set.univ = 1 := measure_univ

/-- The uniformity claim of the source in cardinality form: the weight of `y ← T` at a point `t`
is `(#T)⁻¹` on the support and `0` off it, stated through the canonical mass function `toPMF`;
the per-point weight `(#T)⁻¹` is mathlib's `uniformOfFinset_apply`. -/
theorem weight_eq_card_inv (S : UniformSampler Ω) [DecidableEq S.Y] (t : S.Y) :
    S.toPMF t = if t ∈ S.support_finite.toFinset then (S.support_finite.toFinset.card : ℝ≥0∞)⁻¹
      else 0 := sorry

/-- A structure-floor constructor: given the concrete data of a sampler (a generator, a finite
non-empty support set and the uniformity law), assemble the bundled `UniformSampler`. This is the
companion `def` for the public structure, carrying real data; no instance is registered for the
structure. -/
def ofFinset {Y : Type v} [MeasurableSpace Y] {P : Measure Ω}
    (isProbabilityMeasure : IsProbabilityMeasure P) (T : Set Y) (hT : T.Finite) (hne : T.Nonempty)
    (g : Ω → Y)
    (hunif : HasLaw g
      (PMF.uniformOfFinset hT.toFinset (hT.toFinset_nonempty.mpr hne)).toMeasure P) :
    UniformSampler Ω where
  Y := Y
  P := P
  isProbabilityMeasure := isProbabilityMeasure
  support := T
  support_finite := hT
  support_nonempty := hne
  generator := g
  isUniform := hunif


end UniformSampler
