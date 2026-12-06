/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
/-! Exercise 14.6.4: CRT acceleration of Gaussian elimination. A single
finite integer RAM computes a reduced matrix and the invertible multiplier.
The Θ(m) assumption on len(p) has uniform fixed constants; the claimed m⁴
bound counts actual RAM instructions on binary encoded input and output. -/
@[expose] public section
namespace ANTLocal.Ch14.CRTElimination
open Matrix ANTLocal.MatrixStatements ANTLocal.MatrixEncoding ANTLocal.IntRAM
theorem crt_gaussian_time :
    ∃ program : Program, ∃ storeC storeD : ℕ, 0 < storeC ∧
      ∀ c : ℕ, 0 < c → ∃ C : ℝ, 0 < C ∧
        ∀ m p : ℕ, 0 < m → ∀ hp : p.Prime,
          bitLength (p : ℤ) ≤ c * m → m ≤ c * bitLength (p : ℤ) →
          ∀ A : Matrix (Fin m) (Fin m) (ZMod p),
            ∃ X B : Matrix (Fin m) (Fin m) (ZMod p),
              IsUnit X ∧ X * A = B ∧ IsReduced B ∧
              ComputesWithin program ([(m : ℤ), (p : ℤ)] ++ residueEntries A)
                (residueEntries X ++ residueEntries B) (C * (m : ℝ)^4) storeC storeD := by
  sorry
end ANTLocal.Ch14.CRTElimination
