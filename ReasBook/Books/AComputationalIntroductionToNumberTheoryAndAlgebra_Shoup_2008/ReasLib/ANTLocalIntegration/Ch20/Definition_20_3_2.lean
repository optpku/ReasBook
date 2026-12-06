/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20
theorem squarefree_gcd_and_pthPower {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp : Nat.Prime p)
    (f : F[X]) (hf : f.Monic) (hd : 0 < f.natDegree) :
    (¬ Squarefree f → EuclideanDomain.gcd f f.derivative ≠ 1) ∧
      (EuclideanDomain.gcd f f.derivative = f ↔ f.derivative=0) ∧
      (f.derivative=0 → ∃ g : F[X], g^p=f) := by sorry
end ANTLocal.Ch20
