/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_3_Driven

/-!
# Complete execution paths

For fixed machine data `State`, `inst`, `next`, `start`, a path `w : ExecutionPath ℓ` is complete
when, driving the algorithm along `w`, some executed instruction is a halt instruction. The
executed instructions are exactly the indices below the executed count of the drive's bookkeeping
view.
-/

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- Definition 9.2.3 (1): after using `λ : ExecutionPath ℓ` to drive the algorithm with
instruction labels `inst` and transition `next` on input `start` for up to `ℓ` steps, some
executed instruction is a halt instruction, in which case `λ` is a *complete execution path*. -/
def IsComplete {X : Type u} {ℓ : ℕ} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath ℓ) : Prop :=
  ∃ ρ : DrivenExecution w State inst next start,
    ∃ i : Fin ℓ, i.val < ρ.executedCount ∧ inst (ρ.run i.castSucc) = .halt

/-- Definition 9.2.3 (1), in normal form: the path is complete exactly when a drive along it has
an executed halt instruction. -/
theorem isComplete_iff {X : Type u} {ℓ : ℕ} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath ℓ) :
    IsComplete State inst next start w ↔
      ∃ ρ : DrivenExecution w State inst next start, ∃ i : Fin ℓ,
        i.val < ρ.executedCount ∧ inst (ρ.run i.castSucc) = .halt :=
  Iff.rfl

/-- A complete path is witnessed by an executed halt index of a drive along it. -/
theorem IsComplete.exists_mem_halt {X : Type u} {ℓ : ℕ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsComplete State inst next start w) :
    ∃ ρ : DrivenExecution w State inst next start, ∃ i : Fin ℓ,
      i.val < ρ.executedCount ∧ inst (ρ.run i.castSucc) = .halt :=
  h

/-- A path is complete if some drive along it executes a halt instruction at index `i`. -/
theorem IsComplete.of_mem_halt {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (ρ : DrivenExecution w State inst next start) {i : Fin ℓ}
    (hi : i.val < ρ.executedCount) (h : inst (ρ.run i.castSucc) = .halt) :
    IsComplete State inst next start w :=
  ⟨ρ, i, hi, h⟩

/-- A path is complete if it drives a run whose executed halt index is named by `haltStep`. -/
theorem IsComplete.of_haltStep {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (ρ : DrivenExecution w State inst next start) {i : Fin ℓ} (hi : ρ.haltStep = some i) :
    IsComplete State inst next start w :=
  sorry

/-- Completeness is monotone in the path length: a complete path has a complete one-step
extension along either bit. -/
theorem IsComplete.extend {X : Type u} {ℓ : ℕ} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {w : ExecutionPath ℓ}
    (h : IsComplete State inst next start w) (b : Bool) :
    IsComplete State inst next start (ExecutionPath.extend w b) :=
  sorry

namespace DrivenExecution

variable {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
  {inst : X → InstrLabel} {next : Bool → X → X} {start : X}

/-- Definition 9.2.3 (1) at the level of a named drive: the drive executes a halt instruction at
some point, including the case where it stops before the path is exhausted. -/
def IsComplete (ρ : DrivenExecution w State inst next start) : Prop :=
  ∃ i : Fin ℓ, i.val < ρ.executedCount ∧ inst (ρ.run i.castSucc) = .halt

/-- The halt index named by `haltStep` is executed and carries the halt instruction. -/
lemma haltStep_exists (ρ : DrivenExecution w State inst next start) :
    ρ.IsComplete ↔ ρ.haltStep ≠ none :=
  sorry

/-- The run-indexed completeness companion agrees with the path-level `IsComplete`. -/
theorem isComplete_iff_IsComplete (ρ : DrivenExecution w State inst next start) :
    ρ.IsComplete ↔
      (∃ σ : DrivenExecution w State inst next start, ∃ i : Fin ℓ,
        i.val < σ.executedCount ∧ inst (σ.run i.castSucc) = .halt) :=
  sorry

/-- A path of length zero is complete exactly when its initial state is itself a halt
instruction: with no instruction available to execute, no executed halt exists. -/
theorem isComplete_zero_iff (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (w : ExecutionPath 0) :
    ProbabilisticAlgorithm.IsComplete State inst next start w ↔ False :=
  sorry

end DrivenExecution

end ProbabilisticAlgorithm

end
