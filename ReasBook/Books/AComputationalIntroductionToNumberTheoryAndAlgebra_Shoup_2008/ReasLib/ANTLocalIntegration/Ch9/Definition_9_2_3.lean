/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_3_Driven
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_3_Complete
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_3_Exact
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_6_ExactPathSpan

/-!
# Definition 9.2.3: complete and exact execution paths

The source fixes an algorithm `A` and an input `x` and drives `A` by a finite execution path
`w : ExecutionPath ℓ` for up to `ℓ` steps.

* `IsComplete State inst next start w` (clause 1): the drive along `w` executes a halt
  instruction at some point.
* `IsExact State inst next start w` (clause 2): for `0 < ℓ`, the drive along `w` executes all
  `ℓ` instructions and the executed halt instruction is the `ℓ`-th one, i.e. it sits at
  instruction index `ℓ - 1`.

The operational model (state trace, executed count, executed halt index) lives in
`Ch9.Definition_9_2_3_Driven`; the two predicates and their companion lemmas live in
`Ch9.Definition_9_2_3_Complete` and `Ch9.Definition_9_2_3_Exact`. This file records the labeled
source-facing entries and the `ExactPath` sample-space bridge.

Downstream files that still reference the removed record-level `DrivenExecution.isComplete` should
use the run-indexed companion `DrivenExecution.IsComplete`; the path-level form is
`IsComplete State inst next start w` and the two views are bridged by
`DrivenExecution.isComplete_iff_IsComplete`.
-/

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- Definition 9.2.3 (1): after using `λ : ExecutionPath ℓ` to drive the algorithm with
instruction labels `inst` and transition `next` on input `start` for up to `ℓ` steps, a halt
instruction was executed at some point, in which case `λ` is a *complete execution path*. -/
theorem IsCompleteExecutionPath {X : Type u} {ℓ : ℕ} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath ℓ) :
    IsComplete State inst next start w ↔
      ∃ ρ : DrivenExecution w State inst next start, ∃ i : Fin ℓ,
        i.val < ρ.executedCount ∧ inst (ρ.run i.castSucc) = .halt :=
  sorry

/-- Definition 9.2.3 (2): after using `λ : ExecutionPath ℓ` to drive the algorithm with
instruction labels `inst` and transition `next` on input `start` for up to `ℓ` steps, the
executed halt instruction was the `ℓ`-th instruction executed by the algorithm, in which case
`λ` is an *exact execution path*. -/
theorem IsExactExecutionPath {X : Type u} {ℓ : ℕ} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath ℓ) :
    IsExact State inst next start w ↔
      0 < ℓ ∧ ∃ ρ : DrivenExecution w State inst next start, ρ.executedCount = ℓ ∧
        ∃ i : Fin ℓ, ρ.haltStep = some i ∧ i.val = ℓ - 1 :=
  sorry

/-- An exact execution path is a complete execution path, the bridge used by the prefix-free
counting argument of Theorem 9.2.1. -/
theorem IsExact.isComplete {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsExact State inst next start w) : IsComplete State inst next start w :=
  IsExact.toIsComplete h

/-- The §9.1.2 sample space read through exact drivers: the paths of `ExactPath` whose driving
path is an exact execution path for the fixed machine data. -/
def exactDriverPaths {X : Type u} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) : Set ExactPath :=
  {ω | IsExact State inst next start ω.path}

/-- Membership in the exact-driver sample space is exactness of the underlying path. -/
theorem mem_exactDriverPaths {X : Type u} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {ω : ExactPath} :
    ω ∈ exactDriverPaths State inst next start ↔ IsExact State inst next start ω.path :=
  Iff.rfl

/-- Every exact driver of a path of length `ℓ` lies in the exact-driver sample space. -/
theorem IsExact.exactPath_mem {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsExact State inst next start w) :
    ExactPath.ofPath w ∈ exactDriverPaths State inst next start :=
  h

/-- A one-step extension of a complete execution path is complete. -/
theorem IsComplete.extendPath {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsComplete State inst next start w) (b : Bool) :
    IsComplete State inst next start (ExecutionPath.extend w b) :=
  IsComplete.extend h b

section Checks

-- Definition 9.2.3 (1): the complete execution path predicate of clause 1.
#check @IsComplete
-- Definition 9.2.3 (2): the exact execution path predicate of clause 2.
#check @IsExact
#check @isComplete_iff
#check @isExact_iff
#check @IsExact.toIsComplete
#check @IsExact.last_executed
#check @isExact_zero_iff
#check @DrivenExecution.executedIndices
#check @DrivenExecution.haltIndices
#check @DrivenExecution.IsComplete
#check @DrivenExecution.isComplete_iff_IsComplete
#check @IsComplete.of_haltStep
#check @exactDriverPaths
#check @mem_exactDriverPaths

end Checks

end ProbabilisticAlgorithm

end
