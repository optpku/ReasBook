/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_6_Esymm
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

/-!
# The distinctness probability of an iid family

The reusable owner behind Exercise 8.6.7 (the book's Exercise 8.40). For a probability mass
function `p` on a finite type `S` of outcomes and a finite index type `I` of coordinates,
`PMF.distinctProb I p` is the probability that an `I`-indexed family of independent random
variables, each with common law `p`, takes pairwise distinct values. It is the concrete,
`ℝ`-valued sum over the injective maps `f : I → S` of the product of the point masses along `f`,

  `distinctProb I p = ∑ f : {f : I → S // Function.Injective f}, ∏ i, (p (f i)).toReal`,

so it is data computed from `p`, not a proof obligation. Grouping the injective maps by their image
gives the exact reduction to the elementary symmetric sum `Finset.esymmSum` of the *previous*
exercise (Exercise 8.6.6),

  `distinctProb I p = (card I)! * Finset.esymmSum univ (fun s ↦ (p s).toReal) (card I)`,

so that the maximization `Finset.esymmSum_le_uniform` of Exercise 8.6.6 yields the sharp bound
`PMF.distinctProb_le_uniform`: among all common laws on a fixed finite `S` the distinctness
probability is largest for the uniform law. Only these companion laws are proof obligations; the
functional itself is explicit data.
-/

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

@[expose] public section

universe u v

namespace PMF

variable {I : Type u} {S : Type v}

/-- `PMF.distinctProb I p` is the probability that an `I`-indexed family of independent random
variables, each with common law `p` on the finite set `S`, takes pairwise distinct values. It is the
concrete sum `∑ f : {f : I → S // Function.Injective f}, ∏ i, (p (f i)).toReal` over the injective
maps `f`, i.e. the sum over the `I`-tuples of distinct points of `S` of the joint mass of `p`. -/
noncomputable def distinctProb (I : Type u) [Fintype I] [DecidableEq I]
    {S : Type v} [Fintype S] (p : PMF S) : ℝ := by
  classical
  exact ∑ f : {f : I → S // Function.Injective f}, ∏ i, (p (f.1 i)).toReal

/-- Reduction of `PMF.distinctProb` to the elementary symmetric sum of Exercise 8.6.6: grouping the
injective maps `f : I → S` by their image and using that a subset of size `card I` has `(card I)!`
enumerations, the distinctness probability is
`(card I)! * ∑ T ∈ univ.powersetCard (card I), ∏ t ∈ T, (p t).toReal`, written here through the
reusable owner `Finset.esymmSum`. This is the precise sense in which Exercise 8.6.7 uses the
previous exercise. -/
theorem distinctProb_eq_factorial_mul_esymmSum (I : Type u) [Fintype I] [DecidableEq I]
    {S : Type v} [Fintype S] (p : PMF S) :
    distinctProb I p = (Fintype.card I).factorial *
      Finset.esymmSum Finset.univ (fun s ↦ (p s).toReal) (Fintype.card I) :=
  sorry

/-- Value of `PMF.distinctProb` at the uniform law: for the uniform probability mass function on a
finite non-empty set `S` of size `m = Fintype.card S`, the distinctness probability of a family
indexed by `I` of size `n = Fintype.card I` is the falling-factorial ratio
`n! * C(m, n) * (1/m)ⁿ = m! / ((m − n)! * mⁿ)`. This ties the depth of `distinctProb_le_uniform` to
a concrete closed form. -/
theorem distinctProb_uniform (I : Type u) [Fintype I] [DecidableEq I]
    {S : Type v} [Fintype S] [Nonempty S] :
    distinctProb I (PMF.uniformOfFintype S) =
      (Fintype.card I).factorial * (Nat.choose (Fintype.card S) (Fintype.card I) : ℝ) *
        (Fintype.card S : ℝ)⁻¹ ^ Fintype.card I :=
  sorry

/-- `PMF.distinctProb_le_uniform` (the content of Exercise 8.6.7 at the level of laws): for every
probability mass function `p` on a finite non-empty set `S`, the distinctness probability of the
`I`-indexed family with common law `p` is at most that of the family with common law uniform on `S`.
This is the sharp bound obtained from `Finset.esymmSum_le_uniform` of Exercise 8.6.6 through
`distinctProb_eq_factorial_mul_esymmSum`. -/
theorem distinctProb_le_uniform (I : Type u) [Fintype I] [DecidableEq I]
    {S : Type v} [Fintype S] [Nonempty S] (p : PMF S) :
    distinctProb I p ≤ distinctProb I (PMF.uniformOfFintype S) :=
  sorry

/-- The total mass on a finite value type of the product of point masses of finitely many
probability mass functions is one. -/
theorem sum_prodPMF_eq_one {S : Type v} [Fintype S] (I : Type u) [Fintype I]
    (p : I → PMF S) : ∑ s, ∏ i, p i s = 1 :=
  sorry

/-- The joint law of a finite `I`-tuple of independent coordinates with laws `p i` on a finite value
type `S`, packaged as the product probability mass function `fun s ↦ ∏ i, p i s` on `S`. -/
noncomputable def productPMF (I : Type u) [Fintype I] [DecidableEq I]
    {S : Type v} [Fintype S] (p : I → PMF S) : PMF S :=
  PMF.ofFinset (fun s ↦ ∏ i, p i s) Finset.univ
    (sum_prodPMF_eq_one I p)
    (by intro s hs; exact absurd (Finset.mem_univ s) hs)

/-- The point masses of `PMF.productPMF` are the products of the point masses of the coordinates. -/
theorem productPMF_apply {S : Type v} [Fintype S] (I : Type u) [Fintype I] [DecidableEq I]
    (p : I → PMF S) (s : S) : productPMF I p s = ∏ i, p i s :=
  sorry

/-- Bridge between the sample-space reading of Exercise 8.6.7 and the data owner `PMF.distinctProb`:
if `X` is an `I`-indexed mutually independent family on a probability space `(Ω, P)` whose `i`-th
coordinate has law `(p i).toMeasure` and whose law is carried by the finite value type `S`, then the
probability `P[X i are distinct]` — that is `P.real {ω | Function.Injective (fun i ↦ X i ω)}` —
equals `distinctProb I (PMF.productPMF I p)`, the joint mass of an injective `I`-tuple. The support
condition on each `p i` is what identifies the product law on `S^I` with `distinctProb`. -/
theorem distinctProb_eq_measureReal (I : Type u) [Fintype I] [DecidableEq I]
    {S : Type v} [Fintype S] {Ω : Type u} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : I → Ω → S) (p : I → PMF S) (hX : ∀ i, HasLaw (X i) (p i).toMeasure P)
    (hindep : iIndepFun X P)
    (hXsupp : ∀ i, (p i).support ⊆ (Finset.univ : Finset S)) :
    P.real {ω | Function.Injective (fun i ↦ X i ω)} = distinctProb I (productPMF I p) :=
  sorry

/-- Common-law specialization of the measure-theoretic bridge to `PMF.distinctProb`: if every
coordinate of a mutually independent family `X` has law `q.toMeasure`, and the mass of `q` is
carried by the finite value type `S`, then `P[X i are distinct] = distinctProb I q`. -/
theorem distinctProb_iidLaw {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : I → Ω → S) [Fintype I] [DecidableEq I]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : PMF S) [Fintype S] (hX : ∀ i, HasLaw (X i) q.toMeasure P)
    (hindep : iIndepFun X P)
    (hsupp : q.support ⊆ (Finset.univ : Finset S)) :
    P.real {ω | Function.Injective (fun i ↦ X i ω)} = distinctProb I q :=
  sorry

end PMF
