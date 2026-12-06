/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20
theorem combine_coprime_extension_degrees :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ (r : ℕ) (f : Fin r → F[X]),
        (∀ i, Irreducible (f i)) →
        Pairwise (fun i j ↦ Nat.Coprime (f i).natDegree (f j).natDegree) →
        ∃ (out : FieldRAM.Output F) (g : F[X]), polynomialOutput out g ∧
          g.Monic ∧ Irreducible g ∧ g.natDegree=∏ i, (f i).natDegree ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [r] (List.ofFn f)) out
            (C*(∏ i, (f i).natDegree)^3) (C*((∏ i, (f i).natDegree)+1)^3) := by sorry
end ANTLocal.Ch20
