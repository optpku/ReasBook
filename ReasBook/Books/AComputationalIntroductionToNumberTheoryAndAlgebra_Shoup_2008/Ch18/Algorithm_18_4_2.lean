/-
Authors: Yankun Wang
-/

module
public import Mathlib.Tactic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch18.LinearOracle
open ANTLocal.Computation
/-- The only extra ADT operation is evaluation of the given linear map t.
It cannot solve a system or compute a minimal polynomial as an oracle.
The internal work of the supplied t evaluation is counted separately as one call;
only the caller vector cells belong to this auxiliary storage account. -/
inductive Instr where
  | base (instruction : RandomFieldRAM.Instr)
  | applyLinear (source destination : ℕ)
abbrev Program := List Instr
structure State (F : Type*) where
  machine : FieldRAM.State F
  evaluations : ℕ
def baseCode (code : Program) : RandomFieldRAM.Program := code.map fun i ↦
  match i with
  | .base b => b
  | .applyLinear _ _ => .deterministic .halt
noncomputable def applyLinear {F : Type*} [Field F] {ell : ℕ}
    (t : Module.End F (Fin ell → F)) (source destination : ℕ) (s : FieldRAM.State F) :
    FieldRAM.State F := by
  classical
  let src := s.naturals source
  let dst := s.naturals destination
  let value := t (fun i ↦ s.fields (src+i.val))
  exact {s with
    pc := s.pc+1
    fields := fun j ↦ if h : dst ≤ j ∧ j < dst+ell then value ⟨j-dst,by omega⟩ else s.fields j
    fieldSpace := if ell=0 then s.fieldSpace else max s.fieldSpace (max (src+ell) (dst+ell))}
noncomputable def step {F : Type*} [Field F] [Fintype F] {ell : ℕ}
    (t : Module.End F (Fin ell → F)) (code : Program) (s : State F) : PMF (State F) := by
  classical
  exact if s.machine.status ≠ .running then PMF.pure s else
    match code[s.machine.pc]? with
    | some (.applyLinear source destination) =>
        PMF.pure ⟨applyLinear t source destination s.machine,s.evaluations+1⟩
    | _ => (RandomFieldRAM.step (baseCode code) s.machine).map
        (fun state ↦ ⟨state,s.evaluations⟩)
noncomputable def run {F : Type*} [Field F] [Fintype F] {ell : ℕ}
    (t : Module.End F (Fin ell → F)) (code : Program) (input : FieldRAM.Input F) :
    ℕ → PMF (State F)
  | 0 => PMF.pure ⟨FieldRAM.initial input,0⟩
  | n+1 => (run t code input n).bind (step t code)
noncomputable def expected {F : Type*} [Field F] [Fintype F] {ell : ℕ}
    (t : Module.End F (Fin ell → F)) (code : Program) (input : FieldRAM.Input F)
    (count : State F → ℕ) : ℝ≥0∞ :=
  ⨆ fuel : ℕ, ∑' s : State F, run t code input fuel s*(count s:ℝ≥0∞)
def LasVegasWithin {F : Type*} [Field F] [Fintype F] {ell : ℕ}
    (t : Module.End F (Fin ell → F)) (code : Program) (input : FieldRAM.Input F)
    (spec : FieldRAM.Output F → Prop) (ops calls : ℝ≥0∞) (workspace : ℕ) : Prop := by
  classical
  exact (⨆ fuel : ℕ, ∑' s : State F,
      if s.machine.status=.done then run t code input fuel s else 0)=1 ∧
    (∀ fuel s, s ∈ (run t code input fuel).support → s.machine.status=.done →
      spec (FieldRAM.readOutput s.machine)) ∧
    expected t code input (fun s ↦ s.machine.fieldOps) ≤ ops ∧
    expected t code input State.evaluations ≤ calls ∧
    ∀ fuel s, s ∈ (run t code input fuel).support →
      s.machine.fieldSpace ≤ input.fields.length+workspace
end ANTLocal.Ch18.LinearOracle
namespace ANTLocal.Ch18
open ANTLocal.Computation
theorem linear_orbit_minpoly_algorithm {F : Type*} [Field F] [Fintype F] :
    ∃ (code : LinearOracle.Program) (C : ℕ), 0 < C ∧
      ∀ (ell : ℕ) (t : Module.End F (Fin ell → F)) (b : Fin ell → F), 0 < ell →
        LinearOracle.LasVegasWithin t code ⟨[ell],List.ofFn b⟩
          (fun out ↦ out.naturals=[] ∧ out.fields=polynomialCoefficients (vectorMinpoly t b))
          (C*ell^2) (C*ell) (C*ell) := by sorry
theorem polynomial_orbit_evaluation_strategies {F : Type*} [Field F] [Fintype F] :
    ∃ (warehouse justInTime : LinearOracle.Program) (C : ℕ), 0 < C ∧
      ∀ (ell : ℕ) (t : Module.End F (Fin ell → F)) (b : Fin ell → F) (g : Polynomial F),
        0 < ell → g.natDegree ≤ ell →
          LinearOracle.LasVegasWithin t warehouse
            ⟨[ell,g.natDegree+1],polynomialCoefficients g ++ List.ofFn b⟩
            (fun out ↦ out.naturals=[] ∧ out.fields=List.ofFn ((Polynomial.aeval t g) b))
            (C*ell^2) (C*ell) (C*ell^2) ∧
          LinearOracle.LasVegasWithin t justInTime
            ⟨[ell,g.natDegree+1],polynomialCoefficients g ++ List.ofFn b⟩
            (fun out ↦ out.naturals=[] ∧ out.fields=List.ofFn ((Polynomial.aeval t g) b))
            (C*ell^2) (C*ell) (C*ell) := by sorry
end ANTLocal.Ch18
