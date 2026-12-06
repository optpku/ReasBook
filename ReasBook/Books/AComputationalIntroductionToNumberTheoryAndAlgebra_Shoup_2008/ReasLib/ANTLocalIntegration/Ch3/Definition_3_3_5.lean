/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1

/-!
# Definition 3.3.5: the unit-cost timing rule for the RAM

In §3.2 "Machine models and complexity theory" the source defines the running time of a program on a
given input by "charging 1 unit of time to each instruction executed". The existing RAM API already
owns this convention: `Machine.RAM.unitCost M n = n` is the observable cost of a run of `n`
executed instructions, `Machine.RAM.runsToIn M s t` records that the RAM `M` halts on the memory
state `s` after exactly `t` executed instructions, and `Machine.RAM.runningTime M s` is the
(noncomputable) number of executed instructions of a terminating computation. The source's charge
rule is therefore the checked identity `Machine.RAM.runningTime M s = Machine.RAM.unitCost M t` for
a run `runsToIn M s t`; no new timing definition is introduced.

The source's subsequent remark that each cell can store numbers only in some fixed range is a
realism remark, not part of this charge rule: the precise formal restriction is deferred to the
later §3.3.4, so it is not formalized under this label.
-/

public section

namespace Ch3

/-- The total charge counts the terminating HALT instruction. -/
noncomputable def chargedRunningTime (M : Machine.RAM) (s : ℕ → ℤ) : Option ℕ :=
  @dite (Option ℕ) (M.halts s) (Classical.propDecidable _)
    (fun _ ↦ some (M.unitCost (M.runningTime s + 1))) (fun _ ↦ none)

/-- After t ordinary steps and one HALT instruction, the total charge is t+1. -/
theorem chargedRunningTime_of_runsToIn (M : Machine.RAM) (s : ℕ → ℤ) {t : ℕ}
    (h : M.runsToIn s t) : chargedRunningTime M s = some (t + 1) :=
  sorry

/-- Definition 3.3.5: the source charges 1 unit of time to each instruction executed, so the
pre-HALT transition count of `M` on the memory `s` equals the charge of those transitions.
`chargedRunningTime` additionally charges the final HALT. -/
theorem definition_3_3_5_unit_cost_running_time (M : Machine.RAM) (s : ℕ → ℤ) {t : ℕ}
    (h : Machine.RAM.runsToIn M s t) :
    Machine.RAM.runningTime M s = Machine.RAM.unitCost M t :=
  sorry

end Ch3

end

-- Canonical anchors for Definition 3.3.5.
open Machine in
#check RAM.unitCost
open Machine in
#check RAM.unitCost_spec
open Machine in
#check RAM.runsToIn
open Machine in
#check RAM.runningTime
open Machine in
#check RAM.runningTime_spec
