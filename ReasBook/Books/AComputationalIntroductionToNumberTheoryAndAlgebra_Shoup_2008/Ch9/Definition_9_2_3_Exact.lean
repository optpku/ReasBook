/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_3_Complete

/-!
# Exact execution paths

For fixed machine data `State`, `inst`, `next`, `start`, a path `w : ExecutionPath ℓ` is exact
when the drive along `w` has executed exactly `ℓ` instructions (`0 < ℓ`) and the `ℓ`-th executed
instruction, the executed halt instruction, is a halt. In other words the halt is the last
executed instruction with index `ℓ - 1`.
-/

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- Definition 9.2.3 (2): after using `λ : ExecutionPath ℓ` to drive the algorithm with
instruction labels `inst` and transition `next` on input `start` for up to `ℓ` steps, the
executed halt instruction is the `ℓ`-th instruction executed, in which case `λ` is an *exact
execution path*. -/
def IsExact {X : Type u} {ℓ : ℕ} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath ℓ) : Prop :=
  0 < ℓ ∧ ∃ ρ : DrivenExecution w State inst next start,
    ρ.executedCount = ℓ ∧ DrivenExecution.IsComplete ρ ∧
      ∃ i : Fin ℓ, ρ.haltStep = some i ∧ i.val = ℓ - 1

/-- Definition 9.2.3 (2), in normal form: exactness is a positive length, a drive that executed
all `ℓ` instructions, and an executed halt instruction at the last executed index `ℓ - 1`. -/
theorem isExact_iff {X : Type u} {ℓ : ℕ} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath ℓ) :
    IsExact State inst next start w ↔
      0 < ℓ ∧ ∃ ρ : DrivenExecution w State inst next start,
        ρ.executedCount = ℓ ∧ DrivenExecution.IsComplete ρ ∧
          ∃ i : Fin ℓ, ρ.haltStep = some i ∧ i.val = ℓ - 1 :=
  Iff.rfl

/-- The halt instruction of an exact path is its last executed instruction: the drive executed
the instructions `0, …, i` and `i = ℓ - 1`. -/
theorem IsExact.last_executed {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsExact State inst next start w) :
    ∃ ρ : DrivenExecution w State inst next start, ρ.executedCount = ℓ ∧ ∃ i : Fin ℓ,
      ρ.haltStep = some i ∧ DrivenExecution.IsComplete ρ ∧ i.val = ℓ - 1 ∧
        ρ.executedCount = i.val + 1 :=
  sorry

/-- An exact execution path is a complete execution path: its halt instruction has been
executed. -/
theorem IsExact.toIsComplete {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsExact State inst next start w) : IsComplete State inst next start w :=
  sorry

/-- No path of length `0` is exact: no instruction has been executed. -/
theorem isExact_zero_iff {X : Type u} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath 0) :
    IsExact State inst next start w ↔ False :=
  sorry

/-- An exact path is complete with the same witness drive. -/
theorem IsComplete.of_isExact {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsExact State inst next start w) : IsComplete State inst next start w :=
  sorry

end ProbabilisticAlgorithm

end
