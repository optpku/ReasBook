/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.Independence

/-!
# Complement closure of independence of two events (Remark 8.2.9)

For two events `A` and `B` of a probability space, independence of `A` and `B` is equivalent to
independence of `A` and `Bᶜ`, of `Aᶜ` and `B`, and of `Aᶜ` and `Bᶜ`. The equivalences are owned by
`ReasLib.Probability.Independence` and reused verbatim from mathlib's `IndepSet`.
-/

open MeasureTheory ProbabilityTheory

/- Remark 8.2.9

`A` and `B` are independent if and only if `A` and `Bᶜ` are independent, if and only if `Aᶜ` and `B`
are independent, if and only if `Aᶜ` and `Bᶜ` are independent. -/
#check (ProbabilityTheory.indepSet_compl_right :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω},
    IndepSet A B μ ↔ IndepSet A Bᶜ μ)
#check (ProbabilityTheory.indepSet_compl_left :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω},
    IndepSet A B μ ↔ IndepSet Aᶜ B μ)
#check (ProbabilityTheory.indepSet_compl_compl :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω},
    IndepSet A B μ ↔ IndepSet Aᶜ Bᶜ μ)
