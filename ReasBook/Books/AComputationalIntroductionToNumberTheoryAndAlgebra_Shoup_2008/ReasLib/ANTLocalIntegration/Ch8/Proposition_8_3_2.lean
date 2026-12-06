/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_5_ConditionalDistribution

/-!
# Independence via conditional probabilities

For random variables `X : Ω → S` and `Y : Ω → T` on a finite sample space `Ω` with measurable
singletons, carrying an ambient probability distribution `p : PMF Ω`, independence is characterized
by the equality of the conditional probability `P[X = s | Y = t]` and the unconditional probability
`P[X = s]`, for every value `t` of `Y` with non-zero probability and every `s : S`.

The events `X = s` and `Y = t` are the project owners `rvEvent X s` and `rvEvent Y t` of
Definition 8.3.1; conditional probability is mathlib's `Measure.cond`, written `μ[· | ·]`, and the
unconditional probability `P[X = s]` is the point mass `(p.map X) s` of the law of `X`, which the
bridge `toMeasure_rvEvent_eq_map_apply` identifies with `p.toMeasure (rvEvent X s)`. Independence is
mathlib's `IndepFun`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

@[expose] public section

namespace ProbabilityTheory

universe uΩ uS uT

/-- Proposition 8.3.2: the random variables `X` and `Y` are independent if and only if, for every
value `t` of `Y` with non-zero probability, the conditional probability `P[X = s | Y = t]`
equals the unconditional probability `P[X = s]`, for every value `s` of `X`. Here
`p.toMeasure[rvEvent X s | rvEvent Y t]` is the source's `P[X = s | Y = t]`,
`p.toMeasure (rvEvent X s)` is the source's `P[X = s]` (the law of `X` as `p.map X` by the bridge
`toMeasure_rvEvent_eq_map_apply`), and since the values `t` of
`Y` are quantified over all `t : T`, the side condition `p.toMeasure (rvEvent Y t) ≠ 0` selects
exactly the values taken by `Y` with non-zero probability. -/
theorem indepFun_iff_cond_eq {Ω : Type uΩ} {S : Type uS} {T : Type uT} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (p : PMF Ω) (X : Ω → S) (Y : Ω → T) :
    IndepFun X Y p.toMeasure ↔
      ∀ t : T, p.toMeasure (rvEvent Y t) ≠ 0 →
        ∀ s : S,
          p.toMeasure[rvEvent X s | rvEvent Y t] =
            p.toMeasure (rvEvent X s) := sorry

/-- Conditional probability of the fibers of `X` given the fibers of `Y` under independence, for
every value `t` of `Y` with non-zero probability and every `s : S`. -/
theorem IndepFun.cond_eq {Ω : Type uΩ} {S : Type uS} {T : Type uT} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (p : PMF Ω) (X : Ω → S) (Y : Ω → T) (h : IndepFun X Y p.toMeasure)
    {t : T} (ht : p.toMeasure (rvEvent Y t) ≠ 0) (s : S) :
    p.toMeasure[rvEvent X s | rvEvent Y t] =
      p.toMeasure (rvEvent X s) := sorry

/-- Converse direction of the Proposition 8.3.2 characterization: if for every value `t` of `Y` with
non-zero probability the conditional probability `P[X = s | Y = t]` equals the unconditional
probability `P[X = s]` for all `s : S`, then `X` and `Y` are independent. Here
`IndepFun X Y p.toMeasure` is mathlib's measurable-space independence; the source's finite pointwise
product formula implies it, and for finite spaces with measurable singletons the two notions agree
on the fibers `X = s`, `Y = t` occupied with non-zero probability. -/
theorem indepFun_of_forall_cond_eq {Ω : Type uΩ} {S : Type uS} {T : Type uT} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (p : PMF Ω) (X : Ω → S) (Y : Ω → T)
    (h : ∀ t : T, p.toMeasure (rvEvent Y t) ≠ 0 →
      ∀ s : S,
        p.toMeasure[rvEvent X s | rvEvent Y t] =
          p.toMeasure (rvEvent X s)) :
    IndepFun X Y p.toMeasure := sorry

/-- Independence as equality of conditional and unconditional laws: `X` and `Y` are independent if
and only if, for every value `t` of `Y` with non-zero probability, the conditional distribution of
`X` given `Y = t` equals the distribution `p.map X` of `X`. This records the source's clause that
the conditional distribution of `X` given `Y = t` is the same as the distribution of `X`; the
conditional distribution is `condDist X p (rvEvent Y t) ht` of Definition 8.3.5. -/
theorem indepFun_iff_condDist_eq {Ω : Type uΩ} {S : Type uS} {T : Type uT} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (p : PMF Ω) (X : Ω → S) (Y : Ω → T) :
    IndepFun X Y p.toMeasure ↔
      ∀ t : T, ∀ (ht : p.toMeasure (rvEvent Y t) ≠ 0),
        condDist X p (rvEvent Y t) ht = p.map X := sorry

end ProbabilityTheory
