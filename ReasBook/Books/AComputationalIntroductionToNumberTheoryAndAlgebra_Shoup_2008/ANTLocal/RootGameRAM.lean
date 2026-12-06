/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Data.ZMod.Basic
/-! The source RSA challenge game, as finite causal interaction programs.
The challenge oracle alone draws fresh uniform integers in [1,x]. Solution
calls can address only a previously issued challenge. Their actual invocation
count is retained, including repeats. Replies are binary serialized and
their lengths are charged; the oracle's internal root computation is not.
The player receives n,e,x, never the factorization of n. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.RootGameRAM
open ANTLocal.IntRAM
attribute [local instance] Classical.propDecidable
inductive Instr where
  | deterministic (instruction : IntRAM.Instruction)
  | bit (destination : IntRAM.Destination)
  | challenge (destination : IntRAM.Destination)
  | solution (index : IntRAM.Operand) (destination : IntRAM.Destination)
abbrev Program := List Instr
structure State where
  machine : RandomIntRAM.State
  challenges : List ℕ
  queried : Finset ℕ
  solutionCalls : ℕ
def initial (input : List ℤ) : State := ⟨RandomIntRAM.initial input,[],∅,0⟩
def baseCode (code : Program) : RandomIntRAM.Program := code.map (fun i => match i with
  | .deterministic op => .deterministic op
  | .bit dest => .bit dest
  | _ => .deterministic .halt)
def failed (s : State) : State :=
  {s with machine := ⟨s.machine.core,.fault,s.machine.time+1⟩}
def reply (s : State) (address : ℕ) (xs : List ℤ) (queryCost : ℕ) : State :=
  {s with machine :=
    ⟨⟨s.machine.core.pc+1,RandomIntRAM.writeArray s.machine.core.memory address xs⟩,
      .running,s.machine.time+1+queryCost+xs.length⟩}
def step (code : Program) (x : ℕ) [NeZero x] (rootOracle : ℕ → ℕ) (s : State) : PMF State :=
  if s.machine.status≠.running then PMF.pure s else
    match code.getD s.machine.core.pc (.deterministic .halt) with
    | .challenge dest => match address s.machine.core.memory dest with
      | none => PMF.pure (failed s)
      | some address => (PMF.uniformOfFintype (Fin x)).map (fun a =>
          let next := reply s address (serialize [(s.challenges.length:ℤ),(a.val+1:ℕ)]) 0
          {next with challenges := s.challenges++[a.val+1]})
    | .solution index dest =>
      match read s.machine.core.memory index, address s.machine.core.memory dest with
      | some i, some address =>
        if (0 ≤ i) ∧ (i.toNat < s.challenges.length) then
          let next := reply s address (serialize [(rootOracle (s.challenges.getD i.toNat 0):ℤ)])
            (bitLength i)
          PMF.pure ⟨next.machine, next.challenges, insert i.toNat s.queried, s.solutionCalls + 1⟩
        else PMF.pure (failed s)
      | _,_ => PMF.pure (failed s)
    | _ => (RandomIntRAM.step (baseCode code) RandomIntRAM.noOracles s.machine).map
        (fun next => {s with machine := next})
def run (code : Program) (input : List ℤ) (x : ℕ) [NeZero x] (R : ℕ → ℕ) : ℕ → PMF State
  | 0 => PMF.pure (initial input)
  | t+1 => (run code input x R t).bind (step code x R)
def Wins (n e : ℕ) (s : State) : Prop :=
  ∃ i b : ℕ, i<s.challenges.length ∧ i∉s.queried ∧ 1≤b ∧ b<n ∧
    (b:ZMod n)^e=(s.challenges.getD i 0:ZMod n) ∧
    outputMatches s.machine.core.memory [(i:ℤ),(b:ℤ)]
def winProbability (code : Program) (input : List ℤ) (n e x : ℕ) [NeZero x] (R : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ t : ℕ, ∑' s : State,
    if s.machine.status=.done ∧ Wins n e s then run code input x R t s else 0
def expectedTime (code : Program) (input : List ℤ) (x : ℕ) [NeZero x] (R : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ t : ℕ, ∑' s : State, run code input x R t s*(s.machine.time:ℝ≥0∞)
def expectedSolutionCalls (code : Program) (input : List ℤ) (x : ℕ) [NeZero x] (R : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ t : ℕ, ∑' s : State, run code input x R t s*(s.solutionCalls:ℝ≥0∞)
def StoreBound (code : Program) (input : List ℤ) (x : ℕ) [NeZero x] (R : ℕ → ℕ) (C d : ℕ) : Prop :=
  ∀ t s, s∈(run code input x R t).support → ∀ address,
    (s.machine.core.memory address).natAbs ≤
      C*((serialize input).length+s.machine.time+1)^d
def ValidRootOracle (n e : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 1≤a → a<n → 1≤R a ∧ R a<n ∧ (R a:ZMod n)^e=(a:ZMod n)
end ANTLocal.RootGameRAM
