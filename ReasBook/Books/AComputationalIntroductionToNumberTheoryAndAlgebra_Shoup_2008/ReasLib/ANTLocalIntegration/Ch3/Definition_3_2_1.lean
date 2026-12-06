/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Definition 3.2.1: eventually defined functions

The domain may be a proper subset of the carrier. The required tail is a tail in that carrier,
which can be the nonnegative integers or the nonnegative reals.
-/

open Filter

namespace Asymptotics

public section

theorem eventuallyDefined_atTop_tail {α : Type*} [LinearOrder α] [Nonempty α]
    (domain : Set α) :
    EventuallyDefinedOn atTop domain ↔ ∃ x₀, ∀ x, x₀ ≤ x → x ∈ domain :=
  Filter.eventually_atTop

theorem eventuallyPositive_atTop_tail {α β : Type*} [Zero β] [LinearOrder β]
    [LinearOrder α] [Nonempty α] (g : α → β) :
    EventuallyPositive atTop g ↔ ∃ x₀, ∀ x, x₀ ≤ x → 0 < g x :=
  eventuallyPositive_atTop_iff g

end

end Asymptotics
