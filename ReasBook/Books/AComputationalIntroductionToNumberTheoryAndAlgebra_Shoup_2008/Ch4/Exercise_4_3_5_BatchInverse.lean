/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Units.Basic

/-!
# Batched modular inverses from a single modular inverse

The source (Exercise 4.16 of Shoup, "A Computational Introduction to Number Theory and Algebra")
asks: given `α 1, …, α k ∈ ℤₙ*`, compute the multiplicative inverses `α i⁻¹` using **one**
multiplicative inverse modulo `n` and fewer than `3 * k` multiplications modulo `n`.

The reusable foundation of that exercise is the *Montgomery batch-inversion* scheme and the
arithmetic identities that make it correct. Its data owners are:

* the total product `prefixProd α = α 0 * α 1 * ⋯ * α (k - 1)` of the given family, whose single
  inverse is the one modular inverse the source computes;
* the prefix products `prefixProdBefore α i = α 0 * ⋯ * α (i - 1)` of the left-to-right pass,
  excluding the current factor `α i`;
* the trailing products `suffixProd α i = α i * α (i + 1) * ⋯ * α (k - 1)`;
* the running value `batchValues α inv i = suffixProd α (i + 1) * inv` of the right-to-left pass,
  which for the single computed inverse `inv = (prefixProd α)⁻¹` is `(α 0 * ⋯ * α i)⁻¹`; and
* the computed inverses `batchInverses α inv i = prefixProdBefore α i * batchValues α inv i`.

Seeding `inv := (prefixProd α)⁻¹` makes the scheme correct: the running value is
`batchValues α inv i = (α 0 * ⋯ * α i)⁻¹` and the running prefix is
`prefixProdBefore α i = α 0 * ⋯ * α (i - 1)`, so `batchInverses α inv i = α i⁻¹` and hence
`α i * batchInverses α inv i = 1`. This is exactly the `α i⁻¹` the source asks for, obtained from a
single inversion of the total product.

All five owners are explicit `Type`-valued data built from `Finset.prod`, `ZMod` multiplication, and
the unit inverse `u⁻¹`; none of them is obtained from a proof obligation. Only the `Prop`-valued
correctness statements — the running-product identities of the forwards pass, the batch-inversion
identity `α i * α i⁻¹ = 1`, and the cost count `2 * k + 1 < 3 * k` linking the scheme to the
source's operation bound — are deferred with `sorry`.

The source's own round-trip reading of the input is used throughout: `IsUnit α i` is exactly the
membership `α i ∈ ℤₙ*` (an element of `ZMod n` has a multiplicative inverse if and only if it is a
unit), so `α : Fin k → (ZMod n)ˣ` is the source's `α 1, …, α k ∈ ℤₙ*`.
-/

public section

namespace ZMod

open Finset

variable {n : ℕ}

/-- The total product `∏ i, α i = α 0 * α 1 * ⋯ * α (k - 1)` of the source's family
`α 1, …, α k`. This is the running product whose single inverse is the one multiplicative inverse
modulo `n` that the source's scheme computes. -/
def prefixProd (α : Fin k → (ZMod n)ˣ) : (ZMod n)ˣ :=
  ∏ i : Fin k, α i

/-- The prefix product `α 0 * α 1 * ⋯ * α (i - 1)` of the left-to-right pass, excluding the current
factor `α i`, written over the truncated index set `Fin i.val`. This is what remains of the total
product `prefixProd α` after the factor `α i` and all later factors have been peeled off, and it is
the first factor of the computed inverse `α i⁻¹`. -/
def prefixProdBefore (α : Fin k → (ZMod n)ˣ) (i : Fin k) : (ZMod n)ˣ :=
  ∏ j : Fin i.val, α (Fin.castLE (Nat.le_of_lt i.isLt) j)

/-- The trailing product `α i * α (i + 1) * ⋯ * α (k - 1)` of the factors from `i` on, written over
the index set `Fin k` restricted to `j ≥ i`. Evaluating at `i = k` gives the empty product `1`, so
the trailing product after index `i` is `suffixProd α (i + 1)`. -/
def suffixProd (α : Fin k → (ZMod n)ˣ) (i : ℕ) : (ZMod n)ˣ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin k => i ≤ j.val), α j

/-- The running value of the right-to-left pass: the trail of factors after index `i`,
`suffixProd α (i + 1) = α (i + 1) * ⋯ * α (k - 1)`, times the seed `inv`. With the source's single
computed inverse `inv = (prefixProd α)⁻¹` this is `(α 0 * ⋯ * α i)⁻¹`, the running inverse the
scheme carries as it walks back down the family. -/
def batchValues (α : Fin k → (ZMod n)ˣ) (inv : (ZMod n)ˣ) (i : Fin k) : (ZMod n)ˣ :=
  suffixProd α (i.val + 1) * inv

/-- The computed inverse `α i⁻¹` of the batch-inversion scheme: the running prefix product
`prefixProdBefore α i = α 0 * ⋯ * α (i - 1)` times the running value
`batchValues α inv i = suffixProd α (i + 1) * inv`. With the source's single computed inverse
`inv = (prefixProd α)⁻¹` the two factors multiply to `prefixProd α * (prefixProd α)⁻¹ = 1` after
removing `α i`, so `batchInverses α inv i = α i⁻¹`. -/
def batchInverses (α : Fin k → (ZMod n)ˣ) (inv : (ZMod n)ˣ) (i : Fin k) : (ZMod n)ˣ :=
  prefixProdBefore α i * batchValues α inv i

/-- For k positive inputs there are k−1 prefix multiplications and
two multiplications per element in the backward pass, except the first. -/
def batchMultiplications (k : ℕ) : ℕ :=
  3 * (k - 1)

/-- The leading quantity of the source's operation count `3 * k`, written with the one unit of
slack removed so that the exercise's claim `batchMultiplications k < 3 * k` is expressed with a
single deterministic non-negative constant `batchMultiplicationBound k = 3 * k - 1`. -/
def batchMultiplicationBound (k : ℕ) : ℕ :=
  3 * k - 1

/-- The forwards running-product recursion behind `prefixProdBefore`: appending `α i` to the running
prefix `α 0 * ⋯ * α (i - 1)` recovers the running prefix `α 0 * ⋯ * α i` maintained at the next
step, which is the invariant the source's left-to-right pass maintains. -/
theorem prefixProdBefore_succ {k : ℕ} (α : Fin (k + 1) → (ZMod n)ˣ) (j : Fin k) :
    prefixProdBefore α j.castSucc * α j.castSucc = prefixProdBefore α j.succ :=
  sorry

/-- The prefix, the current factor, and the trailing product of the same index decompose the total
product: `prefixProdBefore α i * α i * suffixProd α (i + 1) = prefixProd α`. This is the invariant
that lets the single inverse of the total product be pushed back through the family. -/
theorem prefixProdBefore_mul_suffixProd (α : Fin k → (ZMod n)ˣ) (i : Fin k) :
    prefixProdBefore α i * α i * suffixProd α (i.val + 1) = prefixProd α :=
  sorry

/-- The recursion identity of the backwards pass: unrolling `suffixProd` once exhibits the
trailing product `α i * ⋯ * α (k - 1)` as `α i` multiplied by the next trailing product
`α (i + 1) * ⋯ * α (k - 1)`, i.e. it walks the single computed inverse backwards through the
family one factor at a time. -/
theorem suffixProd_succ (α : Fin k → (ZMod n)ˣ) (i : ℕ) (h : i + 1 < k) :
    suffixProd α i = α ⟨i, lt_of_le_of_lt (Nat.le_succ i) h⟩ * suffixProd α (i + 1) :=
  sorry

/-- The batch-inversion identity that makes the scheme correct: with the source's single computed
inverse `inv = (prefixProd α)⁻¹`, the value `batchInverses α inv i` returned at index `i` is a
multiplicative inverse of `α i`, i.e. `α i * α i⁻¹ = 1` modulo `n`. The seed is not arbitrary: the
scheme computes only `(α 0 * ⋯ * α (k - 1))⁻¹`. -/
theorem mul_batchInverses (α : Fin k → (ZMod n)ˣ) (inv : (ZMod n)ˣ) (i : Fin k)
    (hinv : inv = (prefixProd α)⁻¹) :
    (α i : ZMod n) * (batchInverses α inv i : ZMod n) = 1 :=
  sorry

/-- `α i⁻¹` computed by the batch scheme is a unit of `ZMod n`, the multiplicative-inverse side of
the source's round trip `IsUnit α i ↔ α i ∈ ℤₙ*`. This companion keeps `batchInverses` usable
through the `ZMod` unit vocabulary rather than through raw inverses. -/
theorem isUnit_batchInverses (α : Fin k → (ZMod n)ˣ) (inv : (ZMod n)ˣ) (i : Fin k) :
    IsUnit ((batchInverses α inv i : (ZMod n)ˣ) : ZMod n) :=
  sorry

/-- The single modular inverse is counted separately from multiplication. -/
theorem batchMultiplications_lt (k : ℕ) (hk : 0 < k) : batchMultiplications k < 3 * k := by
  unfold batchMultiplications
  omega

end ZMod

#check ZMod.prefixProd
#check ZMod.prefixProdBefore
#check ZMod.suffixProd
#check ZMod.batchValues
#check ZMod.batchInverses
#check ZMod.batchMultiplications
#check ZMod.batchMultiplicationBound
#check ZMod.mul_batchInverses
#check Finset.prod_range_succ
#check IsUnit
#check ZMod.unitOfCoprime
#check ZMod.coe_unitOfCoprime

end
