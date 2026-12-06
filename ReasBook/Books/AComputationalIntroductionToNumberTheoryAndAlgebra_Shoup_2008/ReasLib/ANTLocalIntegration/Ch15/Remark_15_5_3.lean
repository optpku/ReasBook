/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Remark 15.5.3: the cost of Gaussian elimination in the relation stage

Shoup, §15.4.2 *The quadratic sieve algorithm*. Stage 2 of the quadratic sieve applies Gaussian
elimination to find dependencies among the `k + 1` collected relation vectors, and this step
"takes time `k^3 · len(n)^{O(1)}`": in the size `k` of the system, the cost of Gaussian
elimination is still `O(k^3)`.

`Ch15.costOf` is the concrete, perturbation-free operation count of Gaussian elimination on a
`k × k` matrix in the form `k^3 + k^2` (elimination plus back-substitution); the `len(n)^{O(1)}`
factor is a per-operation bit-cost multiplier and is not part of its arithmetic operation count.
The labeled entries record the source display `k^3 · len(n)^{O(1)}` (with the bit-cost multiplier
absorbed by `IsBigO`), and the source's continuation "or `exp[(3 + o(1)) log y]`": the cubic
bound rewritten as `exp(3 log k)` and compared with `exp(3 log y)` using the relation volume
estimate `k ≈ y/log y`, which gives `log k ≤ log y` in the form used in the
`max{…, 3 log y}` analysis of the total running time.
-/

public section

namespace Ch15

open Asymptotics Filter

/-- A polynomial upper estimate for the arithmetic operations of Gaussian elimination on a
`k × k` system: `k^3 + k^2` field operations. -/
def costOf (k : ℕ) : ℝ := (k : ℝ) ^ 3 + (k : ℝ) ^ 2

/-- Defining equation of `costOf`. -/
theorem costOf_def (k : ℕ) : costOf k = (k : ℝ) ^ 3 + (k : ℝ) ^ 2 :=
  sorry

/-- The operation count `costOf` is nonnegative. -/
theorem costOf_nonneg (k : ℕ) : 0 ≤ costOf k :=
  sorry

/-- Remark 15.5.3 (1): the cost of Gaussian elimination is still `O(k^3)`, where `k` is the
number of relations, i.e. the number of columns of the relation matrix. This is the
perturbation-free arithmetic operation count: `k` ranges over `k ≥ 1`, and the concrete cost
family is `cost k = costOf k` (the `len(n)^{O(1)}` factor enters only as a per-operation
bit-cost multiplier). -/
theorem gaussianEliminationCost_isBigO_cubic (k : ℕ → ℕ) (hkpos : ∀ n, 1 ≤ k n) {cost : ℕ → ℝ}
    (hcost : ∀ n, cost n = costOf (k n)) :
    cost =O[atTop] (fun n ↦ (k n : ℝ) ^ 3) :=
  sorry

/-- Operation count `k^3 + k^2` is `O(k^3)`. -/
theorem costOf_isBigO_cubic :
    (fun k ↦ costOf k) =O[atTop] (fun k ↦ (k : ℝ) ^ 3) :=
  sorry

/-- The cubic bound `k^3` is `exp(3 log k)` for `k ≥ 1`, the form used in the exponent comparison
of the total running time. -/
theorem cubic_isBigO_expLog (k : ℕ → ℝ) (hk : ∀ n, 1 ≤ k n) :
    (fun n ↦ (k n) ^ 3) =O[atTop] (fun n ↦ Real.exp (3 * Real.log (k n))) :=
  sorry

/-- Remark 15.5.3 (2): the cost of Gaussian elimination is still `O(k^3)`, which the source
also writes as `exp[(3 + o(1)) log y]`, `y` being the smoothness bound. The relation volume
estimate `k ≈ y/log y` enters through the side conditions `log k n ≤ log y n` and `y n ≥ 1`,
and `1 ≤ k n` keeps the relation count positive; the elimination cost profile is the cubic
operation count `cost n = costOf ⌊k n⌋`, while the `len(n)^{O(1)}` bit-cost multiplier is
absorbed by `IsBigO`. Then `cost =O exp(3 log y) =O y^3`, the `3 log y` term compared with the
sieving term in the total running time. -/
theorem gaussianEliminationCost_isBigO_expLog_y (cost y k : ℕ → ℝ)
    (hcost : ∀ n, cost n = costOf (Nat.floor (k n)))
    (hkpos : ∀ n, 1 ≤ k n)
    (hklog : ∀ n, Real.log (k n) ≤ Real.log (y n))
    (hypos : ∀ n, 1 ≤ y n) :
    cost =O[atTop] (fun n ↦ Real.exp (3 * Real.log (y n))) :=
  sorry

/-- The parity dependencies in the sieve use Gaussian elimination on
`k+1` rows with `k` columns, with actual cubic bit complexity. -/
theorem sieve_gaussian_elimination_actual_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K d storeC storeD : ℕ, 0 < K ∧
      ∀ (n k : ℕ), 1 < n → 0 < k → ∀ rows : Fin (k+1) → Fin k → ℤ,
        (∀ i j, (rows i j).natAbs ≤ n.size+1) →
        let input := (k : ℤ) :: (List.ofFn (fun i => List.ofFn (rows i))).flatten
        ∃ c : Fin (k+1) → Bool,
          (∃ i, c i = true) ∧ (∀ j, Even (∑ i, if c i then rows i j else 0)) ∧
          ANTLocal.IntRAM.ComputesWithin program input
            ((List.ofFn c).map (fun b => if b then 1 else 0))
            (K * k^3 * (n.size+1)^d) storeC storeD := by sorry

end Ch15

end
