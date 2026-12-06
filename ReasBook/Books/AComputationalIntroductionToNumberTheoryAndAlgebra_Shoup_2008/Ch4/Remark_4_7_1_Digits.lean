/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Importable high-order digit data of `z = s / t` (Remark 4.7.1)

The source's test harness for Bob's game uses the digit string `z₁, …, z_k` of the decimal expansion
of `z = s / t` and the truncated value `⌊10 ^ k z⌋`. These concrete `Nat` valued data owners are
defined inside `Ch4.Remark_4_7_1`, whose declarations are module-private, so they are not visible to
other modules. This module re-exports the same three definitions under the same names, exactly as
their `Ch4.Remark_4_7_1` definitions read, so that later files (for example the rational
reconstruction algorithm of Algorithm 4.7.2) can import the digit data directly:

* `highDigits s t k = ⌊10 ^ k * s / t⌋`, the source's `⌊10 ^ e z⌋` with `e = k`;
* `digits s t i = ⌊10 ^ i * s / t⌋ % 10`, the source's `zᵢ`;
* `digitsValue s t k = Σ_{i = 1}^{k} zᵢ 10 ^ (k - i)`, the source's step-1 integer `b`.

No proof obligation is attached to any of the three definitions: they are `Nat` divisions and
remainders.
-/

/-- The high-order value of the decimal expansion of `z = s / t` after `k ≥ 1` digits, namely
`⌊10 ^ k * s / t⌋` (the source's `⌊10 ^ e z⌋` with `e = k`). -/
public def highDigits (s t k : ℕ) : ℕ :=
  10 ^ k * s / t

/-- The `i`-th high-order decimal digit of `z = s / t`, namely `zᵢ = ⌊10 ^ i * s / t⌋ % 10` for
`i ≥ 1`. -/
public def digits (s t i : ℕ) : ℕ :=
  10 ^ i * s / t % 10

/-- The source's `b = Σ_{i = 1}^{k} zᵢ 10 ^ (k - i)`: the integer whose base-`10` digits are the
`k` high-order decimal digits `zᵢ` of `z = s / t`, i.e. the integer Bob reconstructs in step 1 of
Algorithm 4.7.2. -/
public def digitsValue (s t k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 k, 10 ^ (k - i) * digits s t i
