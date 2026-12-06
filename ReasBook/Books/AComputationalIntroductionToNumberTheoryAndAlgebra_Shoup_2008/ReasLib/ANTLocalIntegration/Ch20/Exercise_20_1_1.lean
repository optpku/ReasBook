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
theorem supplied_frobenius_modular_composition :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ (f a b : F[X]) (m : ℕ),
        f.Monic → 0 < f.natDegree → a.degree < f.degree → b.degree < f.degree → 0 < m →
        AdjoinRoot.mk f b=(AdjoinRoot.root f)^(Fintype.card F^m) →
        ∃ (out : FieldRAM.Output F) (g : F[X]), polynomialOutput out g ∧
          g.degree < f.degree ∧ AdjoinRoot.mk f g=(AdjoinRoot.mk f a)^(Fintype.card F^m) ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [m,Fintype.card F] [f,a,b]) out
            (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by sorry
end ANTLocal.Ch20
