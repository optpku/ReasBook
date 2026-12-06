/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2
public import Mathlib.Data.Nat.Factorization.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20
noncomputable def distinctPrimeFactorCount (n : ℕ) : ℕ := n.factorization.support.card
theorem irreducibility_prime_degree_tests {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) (hf : f.Monic) (hdegree : 0 < f.natDegree) :
    Irreducible f ↔ f ∣ X^(Fintype.card F^f.natDegree)-X ∧
      ∀ s : ℕ, Nat.Prime s → s ∣ f.natDegree →
        monicGCD (X^(Fintype.card F^(f.natDegree/s))-X) f=1 := by sorry
theorem improved_irreducibility_algorithms :
    ∃ (test1 test2 : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        (∃ out : FieldRAM.Output F, out.fields=[] ∧
          ((out.naturals=[1] ∧ Irreducible f) ∨ (out.naturals=[0] ∧ ¬ Irreducible f)) ∧
          FieldRAM.ComputesWithWorkspace test1 (polynomialInput [Fintype.card F] [f]) out
            (C*(f.natDegree^2*(Nat.sqrt f.natDegree+1)*Nat.size f.natDegree*
              distinctPrimeFactorCount f.natDegree+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2)) ∧
        (∃ out : FieldRAM.Output F, out.fields=[] ∧
          ((out.naturals=[1] ∧ Irreducible f) ∨ (out.naturals=[0] ∧ ¬ Irreducible f)) ∧
          FieldRAM.ComputesWithWorkspace test2 (polynomialInput [Fintype.card F] [f]) out
            (C*(f.natDegree^2*(Nat.sqrt f.natDegree+1)*Nat.size f.natDegree*
              max 1 (Nat.size (distinctPrimeFactorCount f.natDegree))+
                f.natDegree^2*Nat.size (Fintype.card F))) (C*(f.natDegree+1)^2)) := by sorry
end ANTLocal.Ch20
