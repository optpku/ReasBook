/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_1

/-!
# Remark 8.3.1: point-mass agreement forces equality of distributions

Section 8.3 of the source reads `P[X = s]` as the point mass of the random variable `X`; the
distribution of `X` under a probability distribution `p : PMF Ω` is the pushforward law
`rvDist X p = PMF.map X p` on the common value set `S`. Because `X` and `Y` share the codomain
`S`, the distributions coincide as soon as their point masses `P[X = s]` and `P[Y = s]` agree for
every `s ∈ S`; this is the extensionality principle `PMF.ext` for mass functions. No condition on
the images `Set.range X` and `Set.range Y` is needed, and they may indeed differ.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u

/-- Remark 8.3.1 (1): suppose `X` and `Y` are random variables taking values in the same set `S`
and `P[X = s] = P[Y = s]` for all `s ∈ S`, where `P[X = s] = rvDist X p s` is the point mass of
the law of `X` under the distribution `p : PMF Ω` (equivalently the event measure
`p.toMeasure (rvEvent X s)`, by `rvDist_toMeasure`). Then the distributions of `X` and `Y` are
essentially equal, here literally equal: `rvDist X p = rvDist Y p`. No hypothesis on the images
of `X` and `Y` is needed. -/
theorem rvDist_eq_of_apply_eq {Ω S : Type u} (X Y : Ω → S) (p : PMF Ω)
    (h : ∀ s : S, rvDist X p s = rvDist Y p s) : rvDist X p = rvDist Y p := sorry

/-- Companion to Remark 8.3.1: extensional characterization of equality of distributions, the
`PMF.ext_iff` normal form specialized to `rvDist X p` and `rvDist Y p`. -/
theorem rvDist_eq_iff_forall_apply_eq {Ω S : Type u} (X Y : Ω → S) (p : PMF Ω) :
    rvDist X p = rvDist Y p ↔ ∀ s : S, rvDist X p s = rvDist Y p s := sorry

/-- Companion to Remark 8.3.1 in the source's event-measure notation: if the point masses
`P[X = s] = p.toMeasure (rvEvent X s)` and `P[Y = s] = p.toMeasure (rvEvent Y s)` agree for all
`s ∈ S`, then `rvDist X p = rvDist Y p`. The bridge from event measures to law values is
`rvDist_toMeasure`. -/
theorem rvDist_eq_of_pointMass_eq [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] {X Y : Ω → S} (p : PMF Ω)
    (h : ∀ s : S, p.toMeasure (rvEvent X s) = p.toMeasure (rvEvent Y s)) :
    rvDist X p = rvDist Y p := sorry

/-- Companion to Remark 8.3.1 recording the source's conclusion phrase: agreement of the point
masses of `X` and `Y` makes their distributions essentially equal in the sense of
`PMF.EssentiallyEqual` (Definition 8.1.7). -/
theorem essentiallyEqual_rvDist_of_apply_eq [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] {X Y : Ω → S} (p : PMF Ω)
    (h : ∀ s : S, p.toMeasure (rvEvent X s) = p.toMeasure (rvEvent Y s)) :
    (rvDist X p).EssentiallyEqual (rvDist Y p) := sorry

/-- The map on `Fin 3` collapsing the point `2` onto `0`. It is used to illustrate Remark 8.3.1:
together with `id` it gives two variables with different images whose distributions may agree. -/
def collapseNullPoint : Fin 3 → Fin 3 := fun i ↦ if i = 2 then 0 else i

/-- Illustrative example for Remark 8.3.1: `collapseNullPoint` and `id` on `Fin 3` have different
images, since `2` lies in `Set.range id` but not in `Set.range collapseNullPoint`, even though their
distributions are essentially equal whenever the value `2` carries zero mass. -/
theorem range_collapseNullPoint_ne_range_id :
    Set.range collapseNullPoint ≠ Set.range (id : Fin 3 → Fin 3) := sorry

end ProbabilityTheory

end
