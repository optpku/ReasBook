/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieve
/-! Actual expected RAM time, including root finding, initializes and
stride visits. The source's final choices have 2≤y≤z; without such a promise
the cost of processing the primes cannot be omitted when z is small. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SieveTime
open ANTLocal.QuadraticSieve ANTLocal.SmoothRelations ANTLocal.IntRAM ANTLocal.RandomIntRAM
theorem sieve_ram_time :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ n y z : ℕ, 1<n → 2≤y → y≤z →
        ExpectedWithin code [(n:ℤ),(y:ℤ),(z:ℤ)]
          (fun out => out=(sieve n y z).map Int.ofNat)
          (ENNReal.ofReal ((C:ℝ)*z*(1+Real.log (Real.log (y+2)))*
            ((bitLength (n:ℤ)+bitLength (y:ℤ)+bitLength (z:ℤ):ℕ):ℝ)^d))
          storeC storeD := by sorry
theorem reciprocal_prime_bound : ∃ C : ℝ, 0<C ∧ ∀ y : ℕ, 2≤y →
    (∑ p∈primeBase y, (p:ℝ)⁻¹) ≤ C*(1+Real.log (Real.log (y+2))) := by sorry
end ANTLocal.Ch15.SieveTime
