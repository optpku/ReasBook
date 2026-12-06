/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
/-! Binary Jacobi: no arbitrary multiplication or division instruction is
allowed; multiplication/division by two implements one-bit shifts. -/
@[expose] public section
namespace ANTLocal.Ch12.BinaryJacobi
open ANTLocal.IntRAM
def Allowed : Instruction → Prop
  | .arithmetic .add _ _ _ => True
  | .arithmetic .sub _ _ _ => True
  | .arithmetic .mul _ (.constant 2) _ => True
  | .arithmetic .div _ (.constant 2) _ => True
  | .branch _ _ _ _ => True
  | .halt => True
  | _ => False
theorem binary_jacobi_algorithm :
    ∃ program : Program, (∀ op ∈ program, Allowed op) ∧
      ∃ C d storeC storeD : ℕ, 0 < C ∧
        ∀ a : ℤ, ∀ n : ℕ, Odd n → 0 < n →
          ComputesWithin program [a,(n:ℤ)] [jacobiSym a n]
            ((C * (bitLength a + bitLength (n:ℤ))^d : ℕ) : ℝ) storeC storeD := by sorry
end ANTLocal.Ch12.BinaryJacobi
