/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MonoidSLP

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_8_5_MultiExp

/-!
# Exercise 3.8.5: two-phase simultaneous multi-exponentiation in `Z_n`

The source (Exercise 3.36) works in the residue ring `Z_n = ZMod n` with residues
`α 1, …, α k ∈ Z_n` and non-negative exponents `e i` of bit length `len (e i) ≤ ℓ`.
It asks for an algorithm computing `β := α 1 ^ e 1 * ⋯ * α k ^ e k` in `Z_n`,
using at most `ℓ` squarings and `ℓ + 2 ^ k` additional multiplications, in two phases:

- phase 1 uses only `α 1, …, α k` and performs at most `2 ^ k` multiplications in `Z_n`;
- phase 2 uses the exponents `e i` together with the phase-1 data, and performs at most `ℓ`
  squarings and `ℓ` additional multiplications in `Z_n`.

The reusable data owners live in `Ch3.Exercise_3_8_5_MultiExp`: the value `multiExp`, the
phase-1 subproduct table `subProductTable` over the `2 ^ k` bit vectors `Fin k → Bool`, the
loop `phaseTwo`, and the exact operation counts `phaseOneSteps`, `phaseTwoSquareSteps`,
`phaseTwoMultSteps`, `squareSteps`, `multSteps`. The bit length `len (e i)` is `Nat.size (e i)`.

The labeled source-facing entries recorded here are:

- (1) the phase-1 multiplication bound `phaseOneSteps k ≤ 2 ^ k`;
- (2) the phase-2 squaring bound `phaseTwoSquareSteps ℓ ≤ ℓ`;
- (3) the phase-2 multiplication bound `phaseTwoMultSteps ℓ ≤ ℓ`;
- (4) the correctness `phaseTwo n α e ℓ = multiExp n α e` for `len (e i) ≤ ℓ`, together with
  the combined budget `squareSteps ℓ ≤ ℓ` and `multSteps k ℓ ≤ ℓ + 2 ^ k`.

The hypothesis `2 ≤ n` is the nondegenerate reading of the source's "`n` a positive integer": it
makes `ZMod n` nontrivial, so that the residues `α i` and the squares computed in phase 2 are
genuine residue classes.
-/

open Finset Ch3.MultiExp

public section

namespace Ch3

namespace MultiExp

/-- Exercise 3.8.5 (1): the source's phase 1 uses at most `2 ^ k` multiplications in `Z_n`, i.e.
`phaseOneSteps k ≤ 2 ^ k`. The phase-1 loop materializes the `2 ^ k` subproducts
`∏ i ∈ S, α i` of the family `α : Fin k → ZMod n`, each costing one multiplication, apart
from the free empty product. -/
theorem phaseOneSteps_le (k : ℕ) : phaseOneSteps k ≤ 2 ^ k :=
  sorry

/-- Exercise 3.8.5 (2): the source's phase 2 uses at most `ℓ` squarings in `Z_n`, i.e.
`phaseTwoSquareSteps ℓ ≤ ℓ`, one squaring per bit position `j = 0, …, ℓ - 1` scanned by
the loop `phaseTwo`. -/
theorem phaseTwoSquareSteps_le (ℓ : ℕ) : phaseTwoSquareSteps ℓ ≤ ℓ :=
  sorry

/-- Exercise 3.8.5 (3): the source's phase 2 uses at most `ℓ` additional multiplications in `Z_n`,
i.e. `phaseTwoMultSteps ℓ ≤ ℓ`, one phase-1 table multiplication for each bit position
`j = 0, …, ℓ - 1` scanned by the loop `phaseTwo`. -/
theorem phaseTwoMultSteps_le (ℓ : ℕ) : phaseTwoMultSteps ℓ ≤ ℓ :=
  sorry

/-- Exercise 3.8.5 (4) (correctness and combined budget): for `2 ≤ n`, a family of residues
`α : Fin k → ZMod n` and exponents `e : Fin k → ℕ` with bit lengths `len (e i) ≤ ℓ`
(`Nat.size (e i) ≤ ℓ`) for all `i`, the two-phase algorithm of Exercise 3.8.5 computes the
source's value `β = ∏ i, α i ^ e i`, i.e. the loop output `phaseTwo n α e ℓ` equals
`multiExp n α e`. Its combined budget is the source's `ℓ` squarings and `ℓ + 2 ^ k`
additional multiplications, i.e. `squareSteps ℓ ≤ ℓ` and `multSteps k ℓ ≤ ℓ + 2 ^ k`. -/
theorem phaseTwo_eq_multiExp_and_cost (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (α : Fin k → ZMod n)
    (e : Fin k → ℕ) {ℓ : ℕ} (hℓ : ∀ i, (e i).size ≤ ℓ) :
    phaseTwo n α e ℓ = multiExp n α e ∧ squareSteps ℓ ≤ ℓ ∧
      multSteps k ℓ ≤ ℓ + 2 ^ k :=
  sorry


/-- The precomputation is independent of the exponents, and the counts refer to
the executable straight-line programs in both phases. -/
theorem simultaneous_exponentiation_two_phase (k : ℕ) :
    ∃ pre : ANTLocal.MonoidSLP.Circuit, pre.WellFormed k ∧
      pre.squarings = 0 ∧ pre.multiplications ≤ 2 ^ k ∧
      ∀ (ℓ : ℕ) (e : Fin k → ℕ), (∀ i, ANTLocal.IntRAM.bitLength (e i) ≤ ℓ) →
        ∃ post : ANTLocal.MonoidSLP.Circuit, post.WellFormed pre.outputs.length ∧
          post.squarings ≤ ℓ ∧ post.multiplications ≤ ℓ ∧
          ∀ (n : ℕ) (α : Fin k → ZMod n),
            post.eval (pre.eval (List.ofFn α)) = [multiExp n α e] := by
  sorry

end MultiExp

end Ch3

/- Canonical anchors: the source's ring `Z_n = ZMod n`, its exponentiation `α ^ e`, the
chapter's bit length `len` as `Nat.size`, the bit access `e.testBit j`, and the data owners. -/

#check Ch3.MultiExp.multiExp
#check Ch3.MultiExp.subProductTable
#check Ch3.MultiExp.phaseTwo
#check Ch3.MultiExp.phaseOneSteps
#check Ch3.MultiExp.phaseTwoSquareSteps
#check Ch3.MultiExp.phaseTwoMultSteps
#check Ch3.MultiExp.squareSteps
#check Ch3.MultiExp.multSteps
#check ZMod
#check Finset.prod
#check Nat.size
#check Nat.testBit
