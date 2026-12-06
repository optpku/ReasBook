/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Probability.Distributions.Uniform
/-! Finite integer-RAM programs with independent fair random bits and
explicit oracle calls. Input and output use IntRAM's binary serialization.
All deterministic instructions and random bits cost one; an oracle call costs
one plus the lengths of its request and response arrays. No large uniform
integer, semantic output, or time bound is a primitive instruction.

Completed and faulted states are absorbing. Expected time is the supremum
of expectations of actual accumulated finite-run costs in ENNReal. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.RandomIntRAM
open IntRAM
inductive Status where
  | running | done | fault
  deriving DecidableEq
inductive Instr where
  | deterministic (instruction : IntRAM.Instruction)
  | bit (destination : IntRAM.Destination)
  | oracle (key : ℕ) (start length output : IntRAM.Operand)
abbrev Program := List Instr
abbrev Oracles := ℕ → List ℤ → List ℤ
structure State where
  core : IntRAM.State
  status : Status
  time : ℕ

def initial (input : List ℤ) : State := ⟨⟨0, inputMemory input⟩, .running, 0⟩
def deterministicCode (program : Program) : IntRAM.Program :=
  program.map (fun i => match i with | .deterministic op => op | _ => .halt)
def fault (s : State) : State := ⟨s.core, .fault, s.time + 1⟩
def writeArray (memory : Memory) (start : ℕ) (xs : List ℤ) : Memory :=
  fun i => if start ≤ i ∧ i < start + xs.length then xs.getD (i-start) 0 else memory i

noncomputable def step (program : Program) (oracles : Oracles) (s : State) : PMF State := by
  classical
  exact if s.status ≠ .running then PMF.pure s else
    match program.getD s.core.pc (.deterministic .halt) with
    | .deterministic .halt => PMF.pure ⟨s.core, .done, s.time + 1⟩
    | .deterministic _ => match IntRAM.step (deterministicCode program) s.core with
      | some next => PMF.pure ⟨next, .running, s.time+1⟩
      | none => PMF.pure (fault s)
    | .bit dest => match address s.core.memory dest with
      | none => PMF.pure (fault s)
      | some a => (PMF.uniformOfFintype (Fin 2)).map (fun b =>
          ⟨⟨s.core.pc+1, Function.update s.core.memory a (b.val : ℤ)⟩, .running, s.time+1⟩)
    | .oracle key start length output =>
      match read s.core.memory start, read s.core.memory length, read s.core.memory output with
      | some a, some l, some b =>
        if 0 ≤ a ∧ 0 ≤ l ∧ 0 ≤ b then
          let request := (List.range l.toNat).map (fun i => s.core.memory (a.toNat+i))
          let response := oracles key request
          PMF.pure ⟨⟨s.core.pc+1, writeArray s.core.memory b.toNat response⟩,
            .running, s.time + 1 + request.length + response.length⟩
        else PMF.pure (fault s)
      | _, _, _ => PMF.pure (fault s)

noncomputable def run (program : Program) (oracles : Oracles) (input : List ℤ) : ℕ → PMF State
  | 0 => PMF.pure (initial input)
  | n+1 => (run program oracles input n).bind (step program oracles)

noncomputable def doneProbability (program : Program) (oracles : Oracles)
    (input : List ℤ) (fuel : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' s : State, if s.status = .done then run program oracles input fuel s else 0

noncomputable def outcomeProbability (program : Program) (oracles : Oracles)
    (input : List ℤ) (spec : List ℤ → Prop) : ℝ≥0∞ := by
  classical
  exact ⨆ fuel : ℕ, ∑' s : State,
    if s.status = .done ∧ ∃ out, outputMatches s.core.memory out ∧ spec out
    then run program oracles input fuel s else 0

noncomputable def expectedTime (program : Program) (oracles : Oracles)
    (input : List ℤ) : ℝ≥0∞ :=
  ⨆ fuel : ℕ, ∑' s : State, run program oracles input fuel s * (s.time : ℝ≥0∞)

def StoreBound (program : Program) (oracles : Oracles) (input : List ℤ) (C d : ℕ) : Prop :=
  ∀ fuel s, s ∈ (run program oracles input fuel).support → ∀ i,
    (s.core.memory i).natAbs ≤ C * ((serialize input).length+s.time+1)^d

def NoOracle (program : Program) : Prop :=
  ∀ key start length output, Instr.oracle key start length output ∉ program

def noOracles : Oracles := fun _ _ => []

def ExpectedOracleWithin (program : Program) (oracles : Oracles) (input : List ℤ)
    (spec : List ℤ → Prop) (bound : ℝ≥0∞) (C d : ℕ) : Prop :=
  outcomeProbability program oracles input spec = 1 ∧
    expectedTime program oracles input ≤ bound ∧ StoreBound program oracles input C d

def ExpectedWithin (program : Program) (input : List ℤ)
    (spec : List ℤ → Prop) (bound : ℝ≥0∞) (C d : ℕ) : Prop :=
  NoOracle program ∧ ExpectedOracleWithin program noOracles input spec bound C d

/-- For Monte Carlo Statements: almost-sure termination with an encoded
output and a separate lower bound for mathematically correct outputs. -/
def MonteCarloWithin (program : Program) (input : List ℤ)
    (spec : List ℤ → Prop) (success bound : ℝ≥0∞) (C d : ℕ) : Prop :=
  ExpectedWithin program input (fun _ => True) bound C d ∧
    success ≤ outcomeProbability program noOracles input spec

end ANTLocal.RandomIntRAM
