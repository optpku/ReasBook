/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! q-th root extraction for arbitrary q-adic valuation of p−1. Expected
time is √q times a fixed polynomial in len(p), with binary inputs/outputs. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.PrimeDegreeRoots
open ANTLocal.IntRAM ANTLocal.RandomIntRAM
theorem root_extraction :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ p q : ℕ, p.Prime → q.Prime → q ∣ p-1 →
        ∀ α : (ZMod p)ˣ, (∃ β : (ZMod p)ˣ, β^q=α) →
          ExpectedWithin code [(p:ℤ),(q:ℤ),(α.val.val:ℤ)]
            (fun out => ∃ β : (ZMod p)ˣ, β^q=α ∧ out=[(β.val.val:ℤ)])
            (ENNReal.ofReal ((C:ℝ)*Real.sqrt q*(bitLength (p:ℤ):ℝ)^d)) storeC storeD := by sorry
end ANTLocal.Ch12.PrimeDegreeRoots
