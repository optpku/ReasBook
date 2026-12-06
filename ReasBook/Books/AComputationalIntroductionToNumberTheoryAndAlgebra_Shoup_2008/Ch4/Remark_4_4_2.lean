/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2_Cost
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Asymptotics

/-!
# Remark 4.4.2: running time of the modular matrix-product algorithm (Algorithm 4.4.1)

Shoup, §4.4 analyses Algorithm 4.4.1 for fixed matrix dimension `m` and entry-bound bit length `ℓ`.
Steps 1a and 1b together cost `O (m ^ 2 * ℓ ^ 2)`; under the assumption that arithmetic modulo small
primes is constant time, step 1c costs `O (m ^ 3 * k)`, hence `O (m ^ 3 * ℓ)` by `k = O (ℓ)`; step 2
costs `O (m ^ 2 * ℓ ^ 2)` by the Chinese-remainder analysis. The total is
`O (m ^ 2 * ℓ ^ 2 + m ^ 3 * ℓ)`.

## Translation

The four source passages are recorded as the component operation counts `redAB`, `mul`,
`step2` and `total` of `Ch4.ModularMatrixCost`, each `ℕ`-valued in the size parameters
`(m, ℓ)`, together with its component big-`O` bound. `total` is the sum of the three
component costs, kept as data so the aggregation stays visible (`ModularMatrixCost.apply`);
its boundedness is a derived theorem, never a field. The assumption `k = O (ℓ)` is the
existing `Ch4.minimalLengthCost`, and `O (·)` is the canonical `Asymptotics.IsBigO` over the
filter `atTop` on pairs `(m, ℓ)`. Statements only; every proof body is `:= sorry`.
-/

namespace Ch4

public section

/-- Remark 4.4.2: the running-time model of Algorithm 4.4.1 at fixed number of primes `k`, with the
source's component operation counts (steps 1a and 1b jointly, step 1c, step 2, and the total) as
data together with their component big-`O` bounds. The data are explicit parameters and the object
lives in `Type`; the bounds are Prop-valued fields. This is not a typeclass: the model is a
noncanonical choice and is passed explicitly. -/
structure ModularMatrixCost (k : ℕ → ℕ) : Type where
  /-- Cost of steps 1a and 1b together, reducing the matrices `A` and `B` modulo the primes. -/
  redAB : ℕ → ℕ → ℕ
  /-- Cost of step 1c, the `m ^ 3 k` modular matrix multiplications, before using `k = O (ℓ)`. -/
  mul : ℕ → ℕ → ℕ
  /-- Cost of step 2, the Chinese remainder reconstruction of the entries of `C`. -/
  step2 : ℕ → ℕ → ℕ
  /-- Total running time of the algorithm. -/
  total : ℕ → ℕ → ℕ
  /-- The total cost is the sum of the three component costs. -/
  total_eq : ∀ m ℓ : ℕ, total m ℓ = redAB m ℓ + mul m ℓ + step2 m ℓ
  /-- Steps 1a and 1b jointly cost `O (m ^ 2 * ℓ ^ 2)`. -/
  redAB_isBigO :
    (fun p : ℕ × ℕ ↦ ((redAB p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 : ℕ) : ℝ))
  /-- Step 1c costs `O (m ^ 3 * k)` under the constant-time modular arithmetic assumption. -/
  mul_isBigO :
    (fun p : ℕ × ℕ ↦ ((mul p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 ^ 3 * k p.2 : ℕ) : ℝ))
  /-- Step 2 costs `O (m ^ 2 * ℓ ^ 2)` by the Chinese remainder analysis (Theorem 4.6). -/
  step2_isBigO :
    (fun p : ℕ × ℕ ↦ ((step2 p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 : ℕ) : ℝ))

namespace ModularMatrixCost

/-- Constructor for the running-time model from the four explicit component cost functions and the
component big-`O` bounds; the total is required to be the sum of the components. -/
def ofCosts (k : ℕ → ℕ) (redAB mul step2 total : ℕ → ℕ → ℕ)
    (htotal : ∀ m ℓ : ℕ, total m ℓ = redAB m ℓ + mul m ℓ + step2 m ℓ)
    (hredAB :
      (fun p : ℕ × ℕ ↦ ((redAB p.1 p.2 : ℕ) : ℝ)) =O[atTop]
        (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 : ℕ) : ℝ)))
    (hmul :
      (fun p : ℕ × ℕ ↦ ((mul p.1 p.2 : ℕ) : ℝ)) =O[atTop]
        (fun p : ℕ × ℕ ↦ ((p.1 ^ 3 * k p.2 : ℕ) : ℝ)))
    (hstep2 :
      (fun p : ℕ × ℕ ↦ ((step2 p.1 p.2 : ℕ) : ℝ)) =O[atTop]
        (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 : ℕ) : ℝ))) :
    ModularMatrixCost k where
  redAB := redAB
  mul := mul
  step2 := step2
  total := total
  total_eq := htotal
  redAB_isBigO := hredAB
  mul_isBigO := hmul
  step2_isBigO := hstep2

/-- Specification of the running-time model: the three component big-`O` bounds of Remark 4.4.2
hold together, including the intermediate bound `O (m ^ 3 * k)` for step 1c. -/
theorem spec {k : ℕ → ℕ} (C : ModularMatrixCost k) :
    ((fun p : ℕ × ℕ ↦ ((C.redAB p.1 p.2 : ℕ) : ℝ)) =O[atTop]
        (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 : ℕ) : ℝ))) ∧
      ((fun p : ℕ × ℕ ↦ ((C.mul p.1 p.2 : ℕ) : ℝ)) =O[atTop]
        (fun p : ℕ × ℕ ↦ ((p.1 ^ 3 * k p.2 : ℕ) : ℝ))) ∧
      ((fun p : ℕ × ℕ ↦ ((C.step2 p.1 p.2 : ℕ) : ℝ)) =O[atTop]
        (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 : ℕ) : ℝ))) :=
  sorry

/-- The source's cost aggregation: the total running time splits as the sum of steps 1a and 1b, of
step 1c, and of step 2, evaluated at every size pair `(m, ℓ)`. -/
theorem apply {k : ℕ → ℕ} (C : ModularMatrixCost k) (m ℓ : ℕ) :
    C.total m ℓ = C.redAB m ℓ + C.mul m ℓ + C.step2 m ℓ :=
  sorry

end ModularMatrixCost

/-- Remark 4.4.2: the total running time of Algorithm 4.4.1 is `O (m ^ 2 * ℓ ^ 2 + m ^ 3 * ℓ)`,
combining the component bounds of `ModularMatrixCost` with the assumption `k = O (ℓ)`. -/
theorem modularMatrixCost_total_isBigO {k : ℕ → ℕ} (C : ModularMatrixCost k)
    (hk : minimalLengthCost k) :
    (fun p : ℕ × ℕ ↦ ((C.total p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 3 * p.2 : ℕ) : ℝ)) :=
  sorry

/-- Remark 4.4.2: step 1c of Algorithm 4.4.1 is `O (m ^ 3 * ℓ)` once `k = O (ℓ)` is applied to the
intermediate `O (m ^ 3 * k)` bound. -/
theorem modularMatrixCost_mul_isBigO {k : ℕ → ℕ} (C : ModularMatrixCost k)
    (hk : minimalLengthCost k) :
    (fun p : ℕ × ℕ ↦ ((C.mul p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 ^ 3 * p.2 : ℕ) : ℝ)) :=
  sorry

end

end Ch4


@[expose] public section

namespace Ch4.ModularMatrixRAM

open ANTLocal.IntRAM

def entries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : List ℤ :=
  (List.ofFn fun i ↦ List.ofFn fun j ↦ A i j).flatten

def reducedEntries {m k : ℕ} (p : Fin k → ℕ) (A B : Matrix (Fin m) (Fin m) ℤ) : List ℤ :=
  (List.ofFn fun i ↦ (entries A ++ entries B).map (fun x ↦ x % (p i : ℤ))).flatten

def modularProducts {m k : ℕ} {p : Fin k → ℕ} (F : SmallPrimeFamily k p)
    (A B : Matrix (Fin m) (Fin m) ℤ) : List ℤ :=
  (List.ofFn fun i ↦ (List.ofFn fun r ↦ List.ofFn fun t ↦
    (Matrix.Algorithm.reducedProductValue F A B r t i : ℤ)).flatten).flatten

/-- The three programs receive the actual preceding arrays and produce the
actual reductions, modular products and CRT reconstruction. -/
theorem modular_matrix_stage_times (wordC wordD sizeC : ℕ) :
    ∃ reduce multiply reconstruct : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (m M : ℕ), 0 < m → m ≤ M →
      ∀ (F : SourceWordPrimeFamily (bitLength M) (M ^ 2 * m) wordC wordD sizeC)
        (A B : Matrix (Fin m) (Fin m) ℤ),
        (∀ i j, (A i j).natAbs ≤ M ∧ (B i j).natAbs ≤ M) →
        let ell := (bitLength M : ℝ)
        let header := sourceWordPrimeHeader m M F
        let reduced := reducedEntries F.moduli A B
        let products := modularProducts F.family A B
        ComputesRawWithin reduce (header ++ serialize (entries A ++ entries B))
          (header ++ reduced) (K * (m : ℝ) ^ 2 * ell ^ 2) C d ∧
        ComputesRawWithin multiply (header ++ reduced) (header ++ products)
          (K * (m : ℝ) ^ 3 * (F.count : ℝ)) C d ∧
        ComputesRawWithin reconstruct (header ++ products)
          (serialize (entries (Matrix.Algorithm.algorithm_4_4_1 F.family A B)))
          (K * (m : ℝ) ^ 2 * ell ^ 2) C d := by
  sorry

theorem modular_matrix_actual_time (wordC wordD sizeC : ℕ) :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (m M : ℕ), 0 < m → m ≤ M →
      ∀ (F : SourceWordPrimeFamily (bitLength M) (M ^ 2 * m) wordC wordD sizeC)
        (A B : Matrix (Fin m) (Fin m) ℤ),
        (∀ i j, (A i j).natAbs ≤ M ∧ (B i j).natAbs ≤ M) →
        let ell := (bitLength M : ℝ)
        Matrix.Algorithm.algorithm_4_4_1 F.family A B = A * B ∧
        ComputesRawWithin program (sourceWordPrimeHeader m M F ++ serialize (entries A ++ entries B))
          (serialize (entries (A * B))) (K * ((m : ℝ) ^ 2 * ell ^ 2 + (m : ℝ) ^ 3 * ell)) C d := by
  sorry

end Ch4.ModularMatrixRAM
