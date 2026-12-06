/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Field.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
open ANTLocal.Computation
namespace ANTLocal.Ch18
theorem projection_and_combination_costs {F : Type*} [Field F] :
    ∃ (project combine : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (ell M : ℕ), 0 < ell → 0 < M →
        (∀ (s : Fin (2*M) → Fin ell → F) (p : Fin ell → F),
          ∃ out : FieldRAM.Output F, out.naturals=[] ∧
            out.fields=List.ofFn (fun i ↦ ∑ j, p j*s i j) ∧
            FieldRAM.ComputesWithWorkspace project
              ⟨[ell,M],List.ofFn p ++ (List.ofFn fun i ↦ List.ofFn (s i)).flatten⟩ out
              (C*M*ell) (C*M*ell)) ∧
        (∀ (s : Fin (M+1) → Fin ell → F) (c : Fin (M+1) → F),
          ∃ out : FieldRAM.Output F, out.naturals=[] ∧
            out.fields=List.ofFn (fun j ↦ ∑ i, c i*s i j) ∧
            FieldRAM.ComputesWithWorkspace combine
              ⟨[ell,M],List.ofFn c ++ (List.ofFn fun i ↦ List.ofFn (s i)).flatten⟩ out
              (C*M*ell) (C*M*ell)) := by sorry
end ANTLocal.Ch18
