/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Probability.Distributions.Uniform
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Computation.RandomFieldRAM
open FieldRAM
/-- The sole random primitive samples one field element uniformly and
independently of the entire prior history. Its field-arithmetic cost is zero. -/
inductive Instr where
  | deterministic (instruction : FieldRAM.Instr)
  | uniform (address : ℕ)
abbrev Program := List Instr
def deterministicCode (code : Program) : FieldRAM.Program :=
  code.map fun i ↦ match i with
    | .deterministic op => op
    | .uniform _ => .halt
noncomputable def step {F : Type*} [Field F] [Fintype F]
    (code : Program) (s : State F) : PMF (State F) := by
  classical
  exact if s.status ≠ .running then PMF.pure s else
    match code[s.pc]? with
    | some (.uniform address) => (PMF.uniformOfFintype F).map
        (fun a ↦ nextField s (s.naturals address) a [] 0)
    | _ => PMF.pure (FieldRAM.step (deterministicCode code) s)
noncomputable def run {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) : ℕ → PMF (State F)
  | 0 => PMF.pure (initial input)
  | n+1 => (run code input n).bind (step code)
noncomputable def doneProbability {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (fuel : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' s : State F, if s.status = .done then run code input fuel s else 0
noncomputable def outputProbability {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (output : Output F) : ℝ≥0∞ := by
  classical
  exact ⨆ fuel : ℕ, ∑' s : State F,
    if s.status = .done ∧ readOutput s = output then run code input fuel s else 0
/-- Expected accumulated arithmetic charges, obtained as the supremum of
actual finite-prefix expectations; completed states are absorbing. -/
noncomputable def expectedFieldOps {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) : ℝ≥0∞ :=
  ⨆ fuel : ℕ, ∑' s : State F, run code input fuel s * (s.fieldOps : ℝ≥0∞)
def LasVegasWithin {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (spec : Output F → Prop)
    (expectedOpsBound : ℝ≥0∞) (workspaceBound : ℕ) : Prop :=
  (⨆ fuel : ℕ, doneProbability code input fuel) = 1 ∧
  (∀ fuel s, s ∈ (run code input fuel).support →
    s.status = .done → spec (readOutput s)) ∧
  expectedFieldOps code input ≤ expectedOpsBound ∧
  ∀ fuel s, s ∈ (run code input fuel).support →
    s.fieldSpace ≤ input.fields.length + workspaceBound
end ANTLocal.Computation.RandomFieldRAM
