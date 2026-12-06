/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.Div
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch18.Streaming
/-- Write-only committed scalar output is distinct from working field cells.
No instruction can read the emitted stream or use it as scratch storage. -/
inductive Instr where
  | base (instruction : FieldRAM.Instr)
  | emit (address : ℕ)
abbrev Program := List Instr
structure State (F : Type*) where
  machine : FieldRAM.State F
  emitted : List F
def baseCode (code : Program) : FieldRAM.Program := code.map fun i ↦
  match i with
  | .base b => b
  | .emit _ => .halt
noncomputable def step {F : Type*} [Field F] (code : Program) (s : State F) : State F := by
  classical
  exact if s.machine.status ≠ .running then s else
    match code[s.machine.pc]? with
    | some (.emit address) =>
        ⟨FieldRAM.touch {s.machine with pc := s.machine.pc+1} [s.machine.naturals address],
          s.emitted ++ [s.machine.fields (s.machine.naturals address)]⟩
    | _ => ⟨FieldRAM.step (baseCode code) s.machine,s.emitted⟩
noncomputable def run {F : Type*} [Field F] (code : Program) (input : FieldRAM.Input F) :
    ℕ → State F
  | 0 => ⟨FieldRAM.initial input,[]⟩
  | n+1 => step code (run code input n)
def ComputesWithin {F : Type*} [Field F] (code : Program) (input : FieldRAM.Input F)
    (output : List F) (ops workspace : ℕ) : Prop :=
  ∃ fuel : ℕ, let s := run code input fuel
    s.machine.status=.done ∧ s.emitted=output ∧ s.machine.fieldOps ≤ ops ∧
      s.machine.fieldSpace ≤ input.fields.length+workspace
end ANTLocal.Ch18.Streaming
namespace ANTLocal.Ch18.Exercise_18_5_1
theorem transposed_multiplication_and_power_projection {F : Type*} [Field F] :
    ∃ (multiplyProject : FieldRAM.Program) (powers : ANTLocal.Ch18.Streaming.Program) (C : ℕ),
      0 < C ∧ ∀ (f b : F[X]) (pi : Fin f.natDegree → F),
        f.Monic → 0 < f.natDegree → b.degree < f.degree →
        (∃ out : FieldRAM.Output F, out.naturals=[] ∧
          out.fields=List.ofFn (fun j : Fin f.natDegree ↦
            ∑ i : Fin f.natDegree, pi i*((b*X^j.val)%ₘ f).coeff i.val) ∧
          FieldRAM.ComputesWithWorkspace multiplyProject
            ⟨[f.natDegree,b.natDegree+1],
              polynomialCoefficients f ++ polynomialCoefficients b ++ List.ofFn pi⟩ out
            (C*f.natDegree^2) (C*f.natDegree^2)) ∧
        ∀ k : ℕ, 0 < k →
          ANTLocal.Ch18.Streaming.ComputesWithin powers
            ⟨[k,f.natDegree,b.natDegree+1],
              polynomialCoefficients f ++ polynomialCoefficients b ++ List.ofFn pi⟩
            (List.ofFn fun j : Fin k ↦
              ∑ i : Fin f.natDegree, pi i*((b^j.val)%ₘ f).coeff i.val)
            (C*(k*f.natDegree+(Nat.sqrt k+1)*f.natDegree^2))
            (C*(Nat.sqrt k+1)*f.natDegree) := by sorry
end ANTLocal.Ch18.Exercise_18_5_1
