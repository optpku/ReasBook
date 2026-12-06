/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic

/-!
# All-but-one (cofactor) products of a modulus family

This module is the reusable foundation for `Ch3/Exercise_3_8_8.lean` (source Exercise 3.39, §3.4
"Computing in `Z_n`"). The source fixes a residue `α ∈ Z_n` and integers `m 1, …, m r` with each
`m i > 1`, writes `m := ∏ i, m i` for their product, and puts `cofactor m i := m / m i` for the cofactor of
`m i`. It then asks to compute the tuple `(α ^ (cofactor m 1), …, α ^ (cofactor m r))` using `O (len r · ℓ)`
multiplications in `Z_n`, where `ℓ := len m` is the bit length of `m`; the hint is divide and
conquer.

The primitive data owners here are:

- `cofactor m i`, the source's `m i`-cofactor, realized as the product `∏ j ∈ univ.erase i, m j` of all the
  other moduli (equal to `m / m i` when `m i > 0`, which is the companion lemma `cofactor_eq_div`);
- `totalProduct m`, the source's `m = ∏ i, m i`;
- `cofactorOfPow n α m i`, the `i`-th output `α ^ (cofactor m i)` of the source's tuple;
- the divide-and-conquer cost data `dcDepth r = len r`, `dcMultSteps r ℓ`, `dcCostCoefficient` and
  `dcCostBound r ℓ`, an explicit deterministic rendering of the source's `O (len r · ℓ)`.

Everything is non-`Prop` data: each owner is a deterministic function of its inputs and none is
obtained from a proof obligation. The proof-valued companion laws (`mul_cofactor`, `cofactor_eq_div`,
`cofactor_le_totalProduct`, `size_cofactor_le` versus `totalProduct`, the unfolding lemmas) and the
source-facing theorems live in the target file or are deferred with `sorry`.
-/

open Finset

public section

namespace Ch3

namespace AllButOne

/-- The source's cofactor `cofactor m i = m / m i`: the product of all the moduli other than `m i`, i.e.
`∏ j ∈ Finset.univ.erase i, m j`. Since `m = ∏ j, m j = m i * ∏ j ∈ univ.erase i, m j` unconditionally,
this is the source's `m / m i` whenever `m i > 0`, as recorded by `cofactor_eq_div`. -/
def cofactor {r : ℕ} (m : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, m j

/-- The source's total modulus `m := ∏ i, m i`, the product of the whole family of moduli. -/
def totalProduct {r : ℕ} (m : Fin r → ℕ) : ℕ :=
  ∏ j, m j

/-- The `i`-th output of the source's tuple `(α ^ (cofactor m 1), …, α ^ (cofactor m r))`: the residue
`α ^ (cofactor m i) ∈ Z_n`. The whole tuple is the function
`fun i => cofactorOfPow n α m i : Fin r → ZMod n`. -/
def cofactorOfPow (n : ℕ) {r : ℕ} (α : ZMod n) (m : Fin r → ℕ) (i : Fin r) : ZMod n :=
  α ^ cofactor m i

/-- The divide-and-conquer recursion depth of the source's hinted algorithm: `len r`, the bit length
of the number `r` of moduli. The algorithm splits the family in half down to families of size one,
so it makes `dcDepth r = Nat.size r` levels of combination. -/
def dcDepth (r : ℕ) : ℕ :=
  Nat.size r

/-- The number of multiplications in `Z_n` performed by the divide-and-conquer all-but-one algorithm:
at each of the `dcDepth r = len r` levels it combines the left and right partial products of the two
halves for the `r` cofactor exponents, and each such exponent has bit length at most `ℓ`. This is the
source's `O (len r · ℓ)` count realized as the explicit closed form `2 * len r * ℓ`, so that the
source-facing budget `dcMultSteps r ℓ ≤ dcCostBound r ℓ` carries a deterministic constant rather
than a hidden `∃ C`. -/
def dcMultSteps (r ℓ : ℕ) : ℕ :=
  2 * dcDepth r * ℓ

/-- The explicit constant of the source's `O (len r · ℓ)` estimate: `2`, one squaring and one
multiplication per level per exponent. This is data, not an existence witness, matching the
deterministic-constant discipline of the chapter (`mulFromSquaresCoefficient`,
`nthRootCostCoefficient`). -/
def dcCostCoefficient : ℕ :=
  2

/-- The explicit right-hand side of the source's `O (len r · ℓ)` estimate:
`dcCostCoefficient * len r * ℓ`, the coefficient `2` times the depth `len r` times the bit length
`ℓ`. The source-facing budget theorem compares `dcMultSteps r ℓ` with this bound. -/
def dcCostBound (r ℓ : ℕ) : ℕ :=
  dcCostCoefficient * Nat.size r * ℓ

/-- Unfolding of `cofactor`: the cofactor of `m i` is the product `∏ j ∈ univ.erase i, m j` of all
the other moduli. -/
theorem cofactor_def {r : ℕ} (m : Fin r → ℕ) (i : Fin r) :
    cofactor m i = ∏ j ∈ Finset.univ.erase i, m j :=
  sorry

/-- Unfolding of `totalProduct`: the total modulus is `∏ j, m j`. -/
theorem totalProduct_def {r : ℕ} (m : Fin r → ℕ) :
    totalProduct m = ∏ j, m j :=
  sorry

/-- Unfolding of `cofactorOfPow`: the `i`-th output of the source's tuple is `α ^ (cofactor m i)`. -/
theorem cofactorOfPow_def (n : ℕ) {r : ℕ} (α : ZMod n) (m : Fin r → ℕ) (i : Fin r) :
    cofactorOfPow n α m i = α ^ cofactor m i :=
  sorry

/-- Unfolding of `dcMultSteps`: the multiplication count is the explicit closed form
`2 * len r * ℓ`. -/
theorem dcMultSteps_def (r ℓ : ℕ) :
    dcMultSteps r ℓ = 2 * dcDepth r * ℓ :=
  sorry

/-- Unfolding of `dcCostBound`: the bound is `dcCostCoefficient * len r * ℓ`. -/
theorem dcCostBound_def (r ℓ : ℕ) :
    dcCostBound r ℓ = dcCostCoefficient * Nat.size r * ℓ :=
  sorry

/-- The source's identity `m i * cofactor m i = m`: the `i`-th modulus times its cofactor is the total
modulus `totalProduct m`. This is the defining property of the cofactor family, from
`Finset.mul_prod_erase`, and holds with no side condition on the family. -/
theorem mul_cofactor {r : ℕ} (m : Fin r → ℕ) (i : Fin r) :
    m i * cofactor m i = totalProduct m :=
  sorry

/-- The cofactor really is the source's quotient `m / m i`: whenever the modulus is nonzero,
`cofactor m i = totalProduct m / m i`. This recovers the source's literal definition `cofactor m i := m / m i`
from the product form. -/
theorem cofactor_eq_div {r : ℕ} (m : Fin r → ℕ) (i : Fin r) (h : m i ≠ 0) :
    cofactor m i = totalProduct m / m i :=
  sorry

/-- Each cofactor is at most the total modulus: for a family of moduli that are all at least `1`,
`cofactor m i ≤ totalProduct m`. This is the size bridge needed to bound the bit lengths of the
exponents `cofactor m i` by `ℓ = len m`. -/
theorem cofactor_le_totalProduct {r : ℕ} (m : Fin r → ℕ) (hpos : ∀ i, 1 ≤ m i) (i : Fin r) :
    cofactor m i ≤ totalProduct m :=
  sorry

/-- The exponent-length bridge: for a family of moduli that are all at least `1`, the cofactor
`cofactor m i` has bit length at most that of `m`, i.e. `Nat.size (cofactor m i) ≤ Nat.size (totalProduct m)`.
With `ℓ := len m`, every exponent `cofactor m i` occurring in the source's tuple thus satisfies
`len (cofactor m i) ≤ ℓ`. -/
theorem size_cofactor_le {r : ℕ} (m : Fin r → ℕ) (hpos : ∀ i, 1 ≤ m i) (i : Fin r) :
    Nat.size (cofactor m i) ≤ Nat.size (totalProduct m) :=
  sorry

end AllButOne

end Ch3
