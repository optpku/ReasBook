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
theorem degree_and_frobenius_conjugates :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f a : F[X],
        f.Monic → Irreducible f → 0 < f.natDegree → a.degree < f.degree →
        ∃ (out : FieldRAM.Output F) (k : ℕ) (b : List F[X]),
          k=(minpoly F (AdjoinRoot.mk f a)).natDegree ∧ 0 < k ∧ k ≤ f.natDegree ∧
          b.length=k ∧ out.naturals=k::b.map (fun g ↦ g.natDegree+1) ∧
          out.fields=(b.map polynomialCoefficients).flatten ∧
          (∀ i : Fin b.length, (b.get i).degree < f.degree ∧
            AdjoinRoot.mk f (b.get i)=(AdjoinRoot.mk f a)^(Fintype.card F^i.val)) ∧
          (AdjoinRoot.mk f a)^(Fintype.card F^k)=AdjoinRoot.mk f a ∧
          (∀ j : ℕ, 0 < j → (AdjoinRoot.mk f a)^(Fintype.card F^j)=AdjoinRoot.mk f a → k ≤ j) ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f,a]) out
            (C*k*f.natDegree^2*Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) := by sorry
/-- The extension-field implementation performs one binary q-power at a time. -/
theorem degree_and_frobenius_conjugates_in_extension :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]) [Fact (Irreducible f)]
        (α : AdjoinRoot f),
        let q := Fintype.card F
        let k := (minpoly F α).natDegree
        ∃ out : FieldRAM.Output (AdjoinRoot f),
          out.naturals = [k] ∧ out.fields = List.ofFn (fun i : Fin k ↦ α^(q^i.val)) ∧
          FieldRAM.ComputesWithWorkspace code ⟨[q],[α]⟩ out
            (C*k*Nat.size q) (C*(k+1)) := by sorry
end ANTLocal.Ch20
