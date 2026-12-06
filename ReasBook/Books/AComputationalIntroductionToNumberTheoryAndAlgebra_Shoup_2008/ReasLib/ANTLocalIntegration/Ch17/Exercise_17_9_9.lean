/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Algebra.Polynomial.Basic
@[expose] public section
open Polynomial
namespace ANTLocal.Ch17
noncomputable def polynomialFromNatVector {m : ℕ} (a : Fin m → ℕ) : ℤ[X] :=
  ∑ i, Polynomial.monomial i.val (a i:ℤ)
theorem integer_kronecker_multiplication (M : ℕ → ℝ)
    (hM : ANTLocal.IntRAM.WellBehaved M) (hmul : ANTLocal.IntRAM.MultiplicationTimeBound M) :
    ∃ (code : ANTLocal.IntRAM.Program) (C : ℝ) (K D : ℕ), 0 < C ∧
      ∀ (m k : ℕ) (a b : Fin m → ℕ), 0 < m → 0 < k →
        (∀ i, a i < 2^k ∧ b i < 2^k) →
        ANTLocal.IntRAM.ComputesWithin code
          ([(m:ℤ),(k:ℤ)] ++ (List.ofFn a).map Int.ofNat ++ (List.ofFn b).map Int.ofNat)
          (List.ofFn fun i : Fin (2*m-1) ↦
            (polynomialFromNatVector a*polynomialFromNatVector b).coeff i.val)
          (C*M ((k+Nat.size m)*m)) K D := by sorry
end ANTLocal.Ch17
