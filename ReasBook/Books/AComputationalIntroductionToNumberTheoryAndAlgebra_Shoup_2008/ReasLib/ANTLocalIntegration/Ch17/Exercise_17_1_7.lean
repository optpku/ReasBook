/-
Authors: Yankun Wang
-/

module
public import Mathlib.Tactic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17
theorem sliding_window_evaluations {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ (l k : ℕ) (a : Fin l → R) (x : R), 0 < k → k ≤ l →
        ∃ out : Output R, out.naturals = [] ∧
          out.fields = List.ofFn (fun i : Fin (l-k+1) ↦
            ∑ j ∈ Finset.range k, ((List.ofFn a)[i.val+j]?.getD 0) * x^(i.val+j)) ∧
          ComputesWithWorkspace code ⟨[l,k],x::List.ofFn a⟩ out (C*l) (C*l) := by sorry
end ANTLocal.Ch17
