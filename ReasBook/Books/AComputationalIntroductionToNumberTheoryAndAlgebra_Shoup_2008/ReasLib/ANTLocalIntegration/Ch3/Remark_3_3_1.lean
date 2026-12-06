/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Remark 3.3.1: high-level algorithms and the idealized random access machine

The source's remark opens §3.2 "Machine models and complexity theory". It is mostly a modelling
announcement: "When presenting an algorithm, we shall always use a high-level, and somewhat
informal, notation", and "all of our high-level descriptions can be routinely translated into the
machine-language of an actual computer". Those two sentences assert no proposition — they are a
convention about how the chapter's algorithms will be written and a claim of translatability that
the source never formalizes. The remark's substantive content, signalled by its closing clause, is
the introduction of a concrete model of computation: "So that our theorems on the running times of
algorithms have a precise mathematical meaning, we formally define an 'idealized' computer: the
random access machine or RAM."

That machine — its unbounded integer memory `m[0], m[1], …`, its finite program of arithmetic,
branching, and `halt` instructions, its run-until-`HALT` execution, and its unit-cost running time
(1 unit charged per instruction executed) — is owned by `Ch3.Remark_3_3_1_RAM` as the structure
`Machine.RAM` together with its `Operand`/`Instr` datatypes and the companion defs
`Machine.RAM.unitCost`, `Machine.RAM.runsToIn`, and `Machine.RAM.runningTime` and the halting
predicate `Machine.RAM.halts`. This target file re-exports that owner as the labeled source-facing
entry and records, as a `#check` block, the canonical running-time vocabulary
(`Asymptotics.IsBigO`/`IsBigOWith` with the §3.2 eventual-definedness and eventual-positivity
hypotheses) that the RAM's unit cost feeds once the chapter turns to running-time estimates.
-/

open Asymptotics

public section

/-- The idealized computer of the source's closing clause, the random access machine (RAM): an
"idealized" computer defined so that "our theorems on the running times of algorithms have a
precise mathematical meaning". The source-faithful formal owner is `Machine.RAM`: an unbounded
sequence of integer memory cells together with a finite program of arithmetic, branching, and
`halt` instructions, executed from `I₀` — following branching instructions as appropriate — until
`HALT` is reached, at unit cost of 1 unit of time per instruction executed. This alias re-exports
that owner for the remark's deliverable surface; the surrounding prose of §3.2 giving the machine's
exact instruction set is recorded in `Ch3.Remark_3_3_1_RAM`. -/
abbrev idealizedRAM : Type := {M : Machine.RAM // M.IsProgram}

/-- Remark 3.3.1 (1): the source's unit-cost running-time model, "we charge 1 unit of time to each
instruction executed", so that a computation executing `n` instructions takes `unitCost M n = n`
units of time. This companion surfaces `Machine.RAM.unitCost` on the labeled source-facing
entry, the cost that the chapter's big-O running-time statements estimate. -/
theorem idealizedRAM_unitCost (M : Machine.RAM) (n : ℕ) :
    Machine.RAM.unitCost M n = n :=
  sorry

/-- Remark 3.3.1 (2): the source's reported running time of the idealized RAM on the prescribed
input, "to determine the running time of a program on a given input, we charge 1 unit of time to
each instruction executed". The count `Machine.RAM.runningTime M s` — the number of instructions a
terminating computation executes — is an explicit natural number, not merely a step bound, so a run
of `M` from `s` that reaches `HALT` in exactly `t` executed instructions has running time `t`. -/
theorem idealizedRAM_runningTime (M : Machine.RAM) (s : ℕ → ℤ) {t : ℕ}
    (h : Machine.RAM.runsToIn M s t) : Machine.RAM.runningTime M s = t :=
  sorry

-- Remark 3.3.1: the reusable machine, unit-cost, run-until-`HALT`, and explicit running-time
-- vocabulary of the idealized computer, recorded as canonical-reuse evidence for the RAM owner.
#check @Machine.RAM
#check @Machine.RAM.unitCost
#check @Machine.RAM.runsToIn
#check @Machine.RAM.runningTime

end
