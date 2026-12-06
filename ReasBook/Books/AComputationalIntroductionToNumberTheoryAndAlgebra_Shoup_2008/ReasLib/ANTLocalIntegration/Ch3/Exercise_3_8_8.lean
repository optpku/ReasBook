/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MonoidSLP
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_8_8_Cofactor

/-!
# Exercise 3.8.8 (= source Exercise 3.39): all-but-one powers in `Z_n` by divide and conquer

The source (§3.4, source Exercise 3.39) fixes a residue `α ∈ Z_n = ZMod n` and integers
`m 1, …, m r` with each `m i > 1`, writes `m := ∏ i, m i` for their product, and puts
`cofactor m i := m / m i` for the cofactor of `m i`. It asks to compute the tuple
`(α ^ (cofactor m 1), …, α ^ (cofactor m r))` using `O (len r · ℓ)` multiplications in `Z_n`, where `ℓ := len m`
is the bit length of `m`; the hint is divide and conquer.

The reusable data owners live in `Ch3.Exercise_3_8_8_Cofactor`: the cofactor family
`cofactor m i = ∏ j ∈ univ.erase i, m j` (the source's `m i`-cofactor), the total modulus
`totalProduct m = ∏ i, m i` (the source's `m`), the output `cofactorOfPow n α m i = α ^ (cofactor m i)`,
and the cost data `dcDepth r = len r = Nat.size r`, `dcMultSteps r ℓ`, `dcCostCoefficient`,
`dcCostBound r ℓ`. The chapter reads `len` as `Nat.size`.

The labeled source-facing entries recorded here are:

- (1) the budget `dcMultSteps r ℓ ≤ dcCostBound r ℓ`, i.e. `O (len r · ℓ)` multiplications;
- (2) the correctness of the computed tuple `(α ^ (cofactor m i))_i`, together with the source's
  `cofactor m i * m i = m` for every `i`;
- (3) the exponent-length bridge `len (cofactor m i) ≤ ℓ` at `ℓ := len m` under `m i > 1`.

The hypothesis `2 ≤ n` is the nondegenerate reading of the source's "`n` a positive integer": it
makes `ZMod n` nontrivial, so that the residue `α` and the powers `α ^ (cofactor m i)` are genuine
residue classes.
-/

open Finset

public section

namespace Ch3

namespace AllButOne

/-- Exercise 3.8.8 (1) (the multiplication budget): the divide-and-conquer algorithm of the source's
Hint performs at most `dcMultSteps r ℓ` multiplications in `Z_n` to produce the whole tuple
`(α ^ (cofactor m 1), …, α ^ (cofactor m r))`, and `dcMultSteps r ℓ ≤ dcCostBound r ℓ`, i.e.
`2 * len r * ℓ ≤ dcCostCoefficient * len r * ℓ` with the explicit coefficient `dcCostCoefficient = 2`.
This is the source's `O (len r · ℓ)` count with a deterministic constant rather than a hidden `∃ C`. -/
theorem dcMultSteps_le (r ℓ : ℕ) : dcMultSteps r ℓ ≤ dcCostBound r ℓ :=
  sorry

/-- Exercise 3.8.8 (2) (correctness of the computed tuple): for `2 ≤ n`, a residue `α : ZMod n` and
moduli `m : Fin r → ℕ` with each `m i > 1`, the `i`-th value produced by the algorithm is the
source's `α ^ (cofactor m i)`, i.e. `cofactorOfPow n α m i = α ^ cofactor m i`, and each cofactor
satisfies the source's `cofactor m i * m i = m`, i.e. `m i * cofactor m i = totalProduct m`. Thus the function
`fun i ↦ cofactorOfPow n α m i : Fin r → ZMod n` is exactly the source's tuple
`(α ^ (cofactor m 1), …, α ^ (cofactor m r))` (in the same index order) with `m = totalProduct m = ∏ i, m i`. -/
theorem cofactorOfPow_eq_and_mul_cofactor (n : ℕ) (hn : 2 ≤ n) {r : ℕ} (α : ZMod n)
    (m : Fin r → ℕ) (hm : ∀ i, 1 < m i) :
    (∀ i, cofactorOfPow n α m i = α ^ cofactor m i) ∧
      ∀ i, m i * cofactor m i = totalProduct m :=
  sorry

/-- Exercise 3.8.8 (3) (the exponent-length bridge): with `ℓ := len m = Nat.size (totalProduct m)`
the bit length of the total modulus, the moduli `m i` with each `m i > 1` have cofactors of bit
length at most `ℓ`, i.e. `Nat.size (cofactor m i) ≤ ℓ` for every `i`. So every exponent `cofactor m i`
occurring in the source's tuple satisfies `len (cofactor m i) ≤ ℓ`, as assumed by the budget of entry (1). -/
theorem size_cofactor_le_len (n : ℕ) (hn : 2 ≤ n) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 < m i)
    (ℓ : ℕ) (hℓ : ℓ = Nat.size (totalProduct m)) (i : Fin r) :
    Nat.size (cofactor m i) ≤ ℓ :=
  sorry


open Asymptotics in
/-- Divide-and-conquer computes all cofactor powers using one finite operation
graph with a uniform constant. -/
theorem cofactor_power_circuit :
    ∃ K : ℕ, 0 < K ∧ ∀ (r : ℕ) (m : Fin r → ℕ), (∀ i, 1 < m i) →
      ∃ circuit : ANTLocal.MonoidSLP.Circuit, circuit.WellFormed 1 ∧
        circuit.squarings + circuit.multiplications ≤
          K * ANTLocal.IntRAM.bitLength r * ANTLocal.IntRAM.bitLength (totalProduct m) ∧
        ∀ (n : ℕ) (α : ZMod n),
          circuit.eval [α] = List.ofFn (fun i ↦ α ^ cofactor m i) := by
  sorry

open Asymptotics in
/-- The source's final sentence crosses the canonical record boundary. When r
is logarithmic in the product length, simultaneous powers take linear cost. -/
theorem logarithmically_many_cofactor_powers (r : ℕ → ℕ)
    (hr : (fun ℓ ↦ (r ℓ : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ANTLocal.IntRAM.bitLength ℓ : ℝ))) :
    ∃ T : ℕ → ℝ, T =O[Filter.atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ)) ∧
      ∀ (ℓ : ℕ) (m : Fin (r ℓ) → ℕ), (∀ i, 1 < m i) →
        ANTLocal.IntRAM.bitLength (totalProduct m) = ℓ →
        ∃ circuit : ANTLocal.MonoidSLP.Circuit, circuit.WellFormed 1 ∧
          ((circuit.squarings + circuit.multiplications : ℕ) : ℝ) ≤ T ℓ ∧
          ∀ (n : ℕ) (α : ZMod n),
            circuit.eval [α] = List.ofFn (fun i ↦ α ^ cofactor m i) := by
  sorry

end AllButOne

end Ch3

/- Canonical anchors for this item: the source's residue ring `Z_n = ZMod n`, its exponentiation
`α ^ e`, the chapter's bit length `len` as `Nat.size`, the cofactor law `Finset.mul_prod_erase` for
`m i * cofactor m i = m`, the size estimate `Nat.size_le_size`, and the data owners of
`Ch3.AllButOne`. -/
#check ZMod
#check Finset.prod
#check Finset.mul_prod_erase
#check Nat.size
#check Nat.size_le_size
#check Ch3.AllButOne.cofactor
#check Ch3.AllButOne.totalProduct
#check Ch3.AllButOne.cofactorOfPow
#check Ch3.AllButOne.dcDepth
#check Ch3.AllButOne.dcMultSteps
#check Ch3.AllButOne.dcCostCoefficient
#check Ch3.AllButOne.dcCostBound
