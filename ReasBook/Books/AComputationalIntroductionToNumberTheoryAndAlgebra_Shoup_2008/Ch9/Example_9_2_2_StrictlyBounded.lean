/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_3

/-!
# Strictly bounded running time (§9.2, Example 9.2.2)

The source says that an algorithm `A` on input `x` has running time strictly bounded by `ℓ`
when there is a bound `ℓ` (depending on `A` and `x`) such that all execution paths of length `ℓ`
are complete. This module owns that reusable predicate over the existing driven-execution model,
its specification and elimination companions, and the named halting event.
-/

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- The source's "`A`'s running time on input `x` is strictly bounded by `ℓ`": every execution
path `w` of length `ℓ` drives an execution that halts, i.e. every run along `w` is complete.
The machine data (`State`, `inst`, `next`, `start`) are the existing driven-execution model; the
bound `ℓ` depends on the algorithm and on the input, both carried by the binders. -/
def StrictlyBounded {X : Type u} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (ℓ : ℕ) : Prop :=
  ∀ w : ExecutionPath ℓ, ∃ ρ : DrivenExecution w State inst next start, ρ.IsComplete

/-- The defining meaning of strict boundedness: all execution paths of length `ℓ` have a
complete driven run. -/
theorem strictlyBounded_iff {X : Type u} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {ℓ : ℕ} :
    StrictlyBounded State inst next start ℓ ↔
      ∀ w : ExecutionPath ℓ, ∃ ρ : DrivenExecution w State inst next start, ρ.IsComplete :=
  Iff.rfl

/-- A strictly bounded running time makes every length-`ℓ` execution path complete: if the bound
holds, then each path `w` admits a driven run that halts. -/
theorem strictlyBounded_pathComplete {X : Type u} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {ℓ : ℕ}
    (h : StrictlyBounded State inst next start ℓ) (w : ExecutionPath ℓ) :
    ∃ ρ : DrivenExecution w State inst next start, ρ.IsComplete :=
  h w

/-- The halting event of the driven machine at length `ℓ`: the execution paths `w` of length `ℓ`
along which the algorithm executes a halt instruction. -/
def pathComplete {X : Type u} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) (ℓ : ℕ) : Set (ExecutionPath ℓ) :=
  {w | ∃ ρ : DrivenExecution w State inst next start, ρ.IsComplete}

/-- Strict boundedness turns the halting event into the whole space of length-`ℓ` execution
paths. -/
theorem pathComplete_eq_univ_of_strictlyBounded {X : Type u} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X} {ℓ : ℕ}
    (h : StrictlyBounded State inst next start ℓ) :
    pathComplete State inst next start ℓ = Set.univ :=
  sorry

end ProbabilisticAlgorithm

end
