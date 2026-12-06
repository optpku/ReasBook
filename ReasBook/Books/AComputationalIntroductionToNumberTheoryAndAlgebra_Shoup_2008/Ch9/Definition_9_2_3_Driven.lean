/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath

/-!
# Driven runs of a probabilistic algorithm along an execution path

This module owns the explicit finite data of driving an algorithm with instruction labels `inst`
and transition `next` on input `start` along a finite execution path `w : ExecutionPath ℓ`, for
up to `ℓ` steps. A `DrivenRun` is an explicit state trace with its per-step driving law; a
`DrivenExecution` is its bookkeeping view, recording the number of executed instructions and the
executed halt instruction if there is one.

One uniform step convention is used: executing instruction index `i : Fin ℓ` moves the state from
`run i.castSucc` to `run i.succ`, so the source's step `i + 1` (1-based) is Lean index `i`.
`executedCount` is the number of instructions executed by the drive, and `haltStep = some i`
names the executed halt instruction at index `i`.
-/

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- The kinds of instruction relevant to driving an execution: an ordinary (deterministic)
instruction, a `γ ← RAND` instruction consuming the next bit of the execution path, or a halt
instruction. -/
inductive InstrLabel where
  /-- An ordinary deterministic instruction. -/
  | arith
  /-- The randomized instruction `γ ← RAND`, which consumes the next bit of the path. -/
  | randomBit
  /-- A halt instruction. -/
  | halt
  deriving DecidableEq, Repr

/-- One driven instruction at step `i` of the execution path `w`, from the state `x` to the state
`y`. A randomized instruction `γ ← RAND` reads `w i` and reaches the state `next (w i) x`; any
other non-halt instruction moves deterministically to `next false x` and consumes no bit. Bits of
`w` after the executed instructions are never read. -/
def ValidStep {ℓ : ℕ} {X : Type u} (w : ExecutionPath ℓ) (i : Fin ℓ)
    (inst : X → InstrLabel) (next : Bool → X → X) (x y : X) : Prop :=
  inst x ≠ .halt ∧
    ((inst x = .randomBit ∧ next (w i) x = y) ∨ (inst x ≠ .randomBit ∧ y = next false x))

/-- The per-step driving law on an explicit state trace `P : Fin (ℓ + 1) → X`: the trace starts
at `start`, every visited state lies in the source state space `State`, and at every non-halt
position the step is a `ValidStep`. Executing the source's step `i + 1` is Lean index `i`. -/
def DrivenTraceValid {X : Type u} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) {ℓ : ℕ} (w : ExecutionPath ℓ) (P : Fin (ℓ + 1) → X) :
    Prop :=
  P 0 = start ∧ (∀ k : Fin (ℓ + 1), P k ∈ State) ∧
    ∀ i : Fin ℓ, inst (P i.castSucc) ≠ .halt →
      ValidStep w i inst next (P i.castSucc) (P i.succ)

/-- A driven trace starts at `start`. -/
lemma DrivenTraceValid.run_zero {X : Type u} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {ℓ : ℕ} {w : ExecutionPath ℓ} {P : Fin (ℓ + 1) → X}
    (h : DrivenTraceValid State inst next start w P) : P 0 = start :=
  sorry

/-- Every state visited by a driven trace lies in the source state space. -/
lemma DrivenTraceValid.run_mem {X : Type u} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {ℓ : ℕ} {w : ExecutionPath ℓ} {P : Fin (ℓ + 1) → X}
    (h : DrivenTraceValid State inst next start w P) (k : Fin (ℓ + 1)) : P k ∈ State :=
  sorry

/-- At a non-halt position, a driven trace takes the step prescribed by the instruction kind and,
for `γ ← RAND`, by the corresponding path bit. -/
lemma DrivenTraceValid.step {X : Type u} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {ℓ : ℕ} {w : ExecutionPath ℓ} {P : Fin (ℓ + 1) → X}
    (h : DrivenTraceValid State inst next start w P) (i : Fin ℓ)
    (hi : inst (P i.castSucc) ≠ .halt) :
    ValidStep w i inst next (P i.castSucc) (P i.succ) :=
  sorry

/-- The explicit finite data of driving the algorithm with instruction labels `inst` and
transition `next` on input `start` along the execution path `w`: the state trace `run` together
with the driving law. The source's "using `λ` to drive `A` on `x` for up to `ℓ` steps" is
exactly this record. -/
structure DrivenRun {X : Type u} {ℓ : ℕ} (w : ExecutionPath ℓ) (State : Set X)
    (inst : X → InstrLabel) (next : Bool → X → X) (start : X) where
  /-- The state at each instruction position: `run 0 = start` and `run i.succ` is the state
  after executing instruction index `i`. -/
  run : Fin (ℓ + 1) → X
  /-- The trace starts at `start`, stays in the source state space, and obeys the driving law. -/
  valid : DrivenTraceValid State inst next start w run

/-- The driving law of a driven run. -/
lemma DrivenRun.valid' {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (P : DrivenRun w State inst next start) :
    DrivenTraceValid State inst next start w P.run :=
  sorry

/-- The initial state of a driven run is `start`. -/
lemma DrivenRun.run_zero {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (P : DrivenRun w State inst next start) : P.run 0 = start :=
  sorry

/-- Every state visited by a driven run lies in the source state space. -/
lemma DrivenRun.run_mem {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (P : DrivenRun w State inst next start) (k : Fin (ℓ + 1)) : P.run k ∈ State :=
  sorry

/-- A driven run constructed from an explicit state trace and its driving law. -/
def DrivenRun.ofTrace {X : Type u} (State : Set X) (inst : X → InstrLabel)
    (next : Bool → X → X) (start : X) {ℓ : ℕ} (w : ExecutionPath ℓ) (P : Fin (ℓ + 1) → X)
    (h : DrivenTraceValid State inst next start w P) : DrivenRun w State inst next start :=
  ⟨P, h⟩

/-- The trace of `DrivenRun.ofTrace` is the supplied trace. -/
lemma DrivenRun.ofTrace_run {X : Type u} {State : Set X} {inst : X → InstrLabel}
    {next : Bool → X → X} {start : X} {ℓ : ℕ} {w : ExecutionPath ℓ} {P : Fin (ℓ + 1) → X}
    (h : DrivenTraceValid State inst next start w P) :
    (DrivenRun.ofTrace State inst next start w P h).run = P :=
  sorry

/-- The explicit bookkeeping view of a drive: the state trace, the number of executed
instructions, and the executed halt instruction if there is one. The executed prefix is the count
`executedCount`: the instruction index `i` is executed exactly when `i.val < executedCount`. -/
structure DrivenExecution {X : Type u} {ℓ : ℕ} (w : ExecutionPath ℓ) (State : Set X)
    (inst : X → InstrLabel) (next : Bool → X → X) (start : X) where
  /-- The state at each instruction position: `run 0 = start` and `run i.succ` is the state
  after executing instruction index `i`. -/
  run : Fin (ℓ + 1) → X
  /-- The number of instructions executed by the drive, i.e. the executed instruction indices are
  `0, …, executedCount - 1`. -/
  executedCount : ℕ
  /-- The executed halt instruction index, if the run halts. -/
  haltStep : Option (Fin ℓ)
  /-- The initial state is `start` and every recorded state lies in the source state space. -/
  reachable : run 0 = start ∧ State start ∧ ∀ k : Fin (ℓ + 1), run k ∈ State
  /-- The executed prefix is bounded by the path length. -/
  executedCount_le : executedCount ≤ ℓ
  /-- Every executed step is driven by the instruction kind and the corresponding path bit. -/
  valid : ∀ i : Fin ℓ, i.val < executedCount →
    ValidStep w i inst next (run i.castSucc) (run i.succ)
  /-- `haltStep` names exactly the executed halt instructions. -/
  haltStep_spec : ∀ i : Fin ℓ,
    haltStep = some i ↔ i.val < executedCount ∧ inst (run i.castSucc) = .halt
  /-- Nothing is executed after a halt: if an executed instruction is a halt, it is the last
  executed instruction. -/
  halt_absorbs : ∀ i : Fin ℓ, i.val < executedCount → inst (run i.castSucc) = .halt →
    executedCount = i.val + 1

/-- The executed instruction indices of a drive: exactly the indices below `executedCount`. -/
def DrivenExecution.executedIndices {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (ρ : DrivenExecution w State inst next start) : List (Fin ℓ) :=
  (List.finRange ℓ).take ρ.executedCount

/-- The executed halt instruction indices of a drive, in increasing order. -/
def DrivenExecution.haltIndices {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (ρ : DrivenExecution w State inst next start) : List (Fin ℓ) :=
  ρ.executedIndices.filter fun i ↦ inst (ρ.run i.castSucc) == .halt

/-- An instruction index is executed exactly when it lies below the executed count. -/
lemma DrivenExecution.mem_executedIndices {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ}
    {State : Set X} {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (ρ : DrivenExecution w State inst next start) (i : Fin ℓ) :
    i ∈ ρ.executedIndices ↔ i.val < ρ.executedCount :=
  sorry

/-- An executed halt index is an executed instruction index. -/
lemma DrivenExecution.haltStep_mem_executedIndices {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ}
    {State : Set X} {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (ρ : DrivenExecution w State inst next start) {i : Fin ℓ} (hi : ρ.haltStep = some i) :
    i ∈ ρ.executedIndices :=
  sorry

/-- The initial state of a drive is `start`. -/
lemma DrivenExecution.run_zero {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (ρ : DrivenExecution w State inst next start) : ρ.run 0 = start :=
  sorry

/-- Every recorded state of a drive lies in the source state space. -/
lemma DrivenExecution.run_mem {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (ρ : DrivenExecution w State inst next start) (k : Fin (ℓ + 1)) : ρ.run k ∈ State :=
  sorry

/-- The halt index of a drive with an executed halt is its last executed instruction index. -/
lemma DrivenExecution.haltStep_last {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (ρ : DrivenExecution w State inst next start) {i : Fin ℓ} (hi : ρ.haltStep = some i) :
    ρ.executedCount = i.val + 1 :=
  sorry

/-- The bookkeeping view of a driven run along the same path: same trace and driving law, with
the executed step count and the executed halt instruction recovered from the trace. -/
def DrivenRun.toDrivenExecution {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (P : DrivenRun w State inst next start) : DrivenExecution w State inst next start where
  run := P.run
  executedCount :=
    ((List.finRange (ℓ + 1)).takeWhile fun k ↦ inst (P.run k) != .halt).length
  haltStep :=
    ((List.finRange ℓ).find? fun i ↦ inst (P.run i.castSucc) == .halt)
  reachable := by sorry
  executedCount_le := by sorry
  valid := by sorry
  haltStep_spec := by sorry
  halt_absorbs := by sorry

/-- The bookkeeping view keeps the trace of the driven run. -/
lemma DrivenRun.toDrivenExecution_run {X : Type u} {ℓ : ℕ} {w : ExecutionPath ℓ}
    {State : Set X} {inst : X → InstrLabel} {next : Bool → X → X} {start : X}
    (P : DrivenRun w State inst next start) : P.toDrivenExecution.run = P.run :=
  sorry

end ProbabilisticAlgorithm

end
