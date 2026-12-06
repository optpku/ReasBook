/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic

/-!
# Complement closure of independence of two events

For two events `A` and `B` of a probability space `(Ω, μ)`, independence of `A` and `B` is
unaffected by complementing either event or both: `IndepSet A B μ` holds exactly when
`IndepSet A Bᶜ μ`, exactly when `IndepSet Aᶜ B μ`, and exactly when `IndepSet Aᶜ Bᶜ μ` holds.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω}

/-- Complementing the second of two events preserves independence: `A` and `B` are independent
with respect to `μ` if and only if `A` and `Bᶜ` are independent. -/
theorem indepSet_compl_right : IndepSet A B μ ↔ IndepSet A Bᶜ μ :=
  sorry

/-- Complementing the first of two events preserves independence: `A` and `B` are independent
with respect to `μ` if and only if `Aᶜ` and `B` are independent. -/
theorem indepSet_compl_left : IndepSet A B μ ↔ IndepSet Aᶜ B μ :=
  sorry

/-- Complementing both of two events preserves independence: `A` and `B` are independent with
respect to `μ` if and only if `Aᶜ` and `Bᶜ` are independent. -/
theorem indepSet_compl_compl : IndepSet A B μ ↔ IndepSet Aᶜ Bᶜ μ :=
  sorry

end ProbabilityTheory
