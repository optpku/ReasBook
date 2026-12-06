/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic

/-!
# Two-phase simultaneous multi-exponentiation primitives in `ZMod n`

This module is the reusable foundation for `Ch3/Exercise_3_8_5.lean` (source Exercise 3.36). The
with residues `α 1, …, α k ∈ Z_n` and
exponents `e 1, …, e k` of bit length `len (e i) ≤ ℓ`. It asks for an
algorithm computing `β := α 1 ^ e 1 * ⋯ * α k ^ e k` in `Z_n` in two phases:

- phase 1 uses only `α 1, …, α k` and performs at most `2 ^ k` multiplications in `Z_n`;
- phase 2 uses the exponents `e i` together with the phase-1 data and performs at most `ℓ`
  squarings and `ℓ` additional multiplications in `Z_n`.

The primitive data owners here are:

- `multiExp`, the source's value `β = ∏ i, α i ^ e i`;
- `subProductTable`, the phase-1 table of the `2 ^ k` subproducts `∏ i ∈ S, α i` indexed by the
  bit vectors `Fin k → Bool` (the source's array `T`, one entry per subset);
- `phaseTwo`, the phase-2 square-and-multiply loop output, which folds
  `β ↦ β ^ 2 * subProductTable n α (fun i ↦ (e i).testBit j)` over the bit positions
  `j = ℓ - 1, …, 0`;
- the exact operation counts `phaseOneSteps`, `phaseTwoSquareSteps`, `phaseTwoMultSteps`,
  `squareSteps`, `multSteps`.

These are non-`Prop` data: each is a deterministic function of its inputs and none is obtained from
a proof obligation. The theorem statements about them live in the source-facing target file.
-/

open Finset

public section

namespace Ch3

namespace MultiExp

/-- The source's value `β := α 1 ^ e 1 * ⋯ * α k ^ e k`, the product of the powers of the
`α : Fin k → ZMod n` with the exponent family `e : Fin k → ℕ`. -/
def multiExp (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) (e : Fin k → ℕ) : ZMod n :=
  ∏ i, α i ^ e i

/-- The phase-1 subproduct table of the source's first phase: to each subset `S` of the
index set — written as its indicator bit vector `ε : Fin k → Bool` — it assigns the
subproduct `∏ i, if ε i then α i else 1`. There are `Fintype.card (Fin k → Bool) = 2 ^ k`
such entries, the source's `2 ^ k` phase-1 values. -/
def subProductTable (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) : (Fin k → Bool) → ZMod n :=
  fun ε => ∏ i, if ε i then α i else 1

/-- Build all subset products in binary mask order, one new multiplication per
nonempty subset. Appending the old table multiplied by the next input implements
the transition from k to k+1 bases. -/
def tabulateSubProducts (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) : List (ZMod n) :=
  (List.ofFn α).foldl (fun table a ↦ table ++ table.map (· * a)) [1]

def subsetMask {k : ℕ} (ε : Fin k → Bool) : ℕ :=
  ∑ i, if ε i then 2 ^ (i : ℕ) else 0

theorem tabulateSubProducts_get {n k : ℕ} (α : Fin k → ZMod n) (ε : Fin k → Bool) :
    (tabulateSubProducts n α).getD (subsetMask ε) 1 = subProductTable n α ε := by
  sorry

/-- The second phase reads the precomputed table and scans exponent bits from
most significant to least significant, as required by Horner evaluation. -/
def phaseTwo (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) (e : Fin k → ℕ) (ℓ : ℕ) : ZMod n :=
  let table := tabulateSubProducts n α
  (List.range ℓ).reverse.foldl
    (fun β j ↦ β ^ 2 * table.getD (subsetMask (fun i ↦ (e i).testBit j)) 1)
    1

/-- The number of multiplications in `Z_n` used by the source's phase 1: the `2 ^ k` entries of the
subproduct table `T`, of which the empty product `T[0] = 1` is free, so `2 ^ k - 1` of them are
obtained by multiplication. Thus `phaseOneSteps k ≤ 2 ^ k`, the source's phase-1 bound. -/
def phaseOneSteps (k : ℕ) : ℕ :=
  2 ^ k - 1

/-- The number of squarings in `Z_n` used by the source's phase 2, one per bit position
`j = 0, …, ℓ - 1`. -/
def phaseTwoSquareSteps (ℓ : ℕ) : ℕ :=
  ℓ

/-- The number of additional multiplications in `Z_n` used by the source's phase 2, one table
multiplication per bit position `j = 0, …, ℓ - 1`. -/
def phaseTwoMultSteps (ℓ : ℕ) : ℕ :=
  ℓ

/-- The total number of squarings in `Z_n` of the two-phase algorithm: the source's `ℓ` squarings,
all of them performed in phase 2. -/
def squareSteps (ℓ : ℕ) : ℕ :=
  ℓ

/-- The total number of additional multiplications in `Z_n` of the two-phase algorithm: the
`2 ^ k` phase-1 multiplications together with the `ℓ` phase-2 multiplications, i.e.
`ℓ + 2 ^ k`, the source's combined multiplication bound. -/
def multSteps (k ℓ : ℕ) : ℕ :=
  ℓ + 2 ^ k

/-- Unfolding of `multiExp`: the value `β` is the product `∏ i, α i ^ e i`. -/
theorem multiExp_def (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) (e : Fin k → ℕ) :
    multiExp n α e = ∏ i, α i ^ e i :=
  sorry

/-- Unfolding of `subProductTable`: the `ε`-th table entry is `∏ i, if ε i then α i else 1`. -/
theorem subProductTable_def (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) :
    subProductTable n α = fun ε => ∏ i, if ε i then α i else 1 :=
  sorry

/-- Pointwise form of the phase-1 table: the entry selected by the bit vector `ε` is
`∏ i, if ε i then α i else 1`. -/
theorem subProductTable_apply (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) (ε : Fin k → Bool) :
    subProductTable n α ε = ∏ i, if ε i then α i else 1 :=
  sorry

/-- Unfolding of `phaseTwo`: the loop folds
`β ↦ β ^ 2 * subProductTable n α (fun i ↦ (e i).testBit j)` over the bit positions `j = ℓ - 1, …, 0`,
starting from `1`. -/
theorem phaseTwo_def (n : ℕ) {k : ℕ} (α : Fin k → ZMod n) (e : Fin k → ℕ) (ℓ : ℕ) :
    phaseTwo n α e ℓ =
      (List.range ℓ).reverse.foldl
        (fun β j => β ^ 2 * subProductTable n α (fun i => (e i).testBit j))
        1 :=
  sorry

/-- The phase-1 table has exactly `2 ^ k` entries, `Fintype.card (Fin k → Bool) = 2 ^ k`, so the
source's phase-1 loop runs over the `2 ^ k` subproducts. -/
theorem subProductTable_card (k : ℕ) :
    Fintype.card (Fin k → Bool) = 2 ^ k :=
  sorry

/-- Equal-base bridge: when all the bases of the family coincide (`α i = α` for every `i`), the
source's value `∏ i, α i ^ e i` collapses to the single power `α ^ ∑ i, e i`. -/
theorem multiExp_eq_pow_of_const (n : ℕ) {k : ℕ} {α : ZMod n} (e : Fin k → ℕ) :
    multiExp n (fun _ => α) e = α ^ ∑ i, e i :=
  sorry

/-- Empty-family bridge: with no residues (`k = 0`) the source's value is the empty product `1`. -/
theorem multiExp_empty (n : ℕ) :
    multiExp n (fun i : Fin 0 => (0 : ZMod n)) (fun i : Fin 0 => 0) = 1 :=
  sorry

end MultiExp

end Ch3
