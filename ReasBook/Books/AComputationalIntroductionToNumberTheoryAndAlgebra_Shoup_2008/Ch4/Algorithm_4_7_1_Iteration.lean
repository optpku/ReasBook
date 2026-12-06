/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Alice's decimal-digit iteration (Algorithm 4.7.1)

The source (Shoup, §4.6.1) equips Alice with a "simple, iterative algorithm to compute
`z₁, …, z_k`, for arbitrary `k ≥ 1`, after she chooses `s` and `t`":

```
x₁ ← s
for i ← 1 to k do
  yᵢ ← 10 xᵢ
  zᵢ ← ⌊yᵢ / t⌋
  x_{i+1} ← yᵢ mod t
output z₁, …, z_k
```

This module owns the primitive, reusable data of that iteration on a chosen pair `(s, t)`: the
state sequence `aliceX` read off by the recurrence `aliceX s t 0 = s` and
`aliceX s t (i + 1) = 10 * aliceX s t i % t` (the source's `x₁, x₂, …`, zero-indexed so that
`aliceX s t i` is the source's `x_{i+1}`), together with the derived quantities `aliceY` (the
source's `yᵢ = 10 xᵢ`) and `aliceZ` (the source's output digit `zᵢ = ⌊yᵢ / t⌋`).

Every declaration here is concrete `Nat` arithmetic: `aliceX`, `aliceY` and `aliceZ` carry no
proof obligation, and only the `Prop`-valued companion lemmas below (the source's correctness
identities for `xᵢ` and `zᵢ`) are deferred. The digit owner `digits s t i = ⌊10 ^ i * s / t⌋ % 10`
of `Ch4.Remark_4_7_1_Digits` is the canonical target of the `zᵢ` identity; it is not imported here
so that this foundation stays free of item-specific dependencies.
-/

public section

namespace DigitExpansion

/-- Alice's state sequence `x₁, x₂, …` of Algorithm 4.7.1, zero-indexed: `aliceX s t i` is the
source's `x_{i+1}`. The recurrence is the source's `x₁ ← s` and `x_{i+1} ← yᵢ mod t`, i.e.
`x_{i+1} = 10 xᵢ mod t`. -/
def aliceX (s t : ℕ) : ℕ → ℕ
  | 0 => s
  | i + 1 => 10 * aliceX s t i % t

/-- The source's `yᵢ = 10 xᵢ` of Algorithm 4.7.1. -/
def aliceY (s t i : ℕ) : ℕ :=
  10 * aliceX s t i

/-- The source's output digit `zᵢ = ⌊yᵢ / t⌋` of Algorithm 4.7.1, zero-indexed: `aliceZ s t i` is
the source's `z_{i+1}`. -/
def aliceZ (s t i : ℕ) : ℕ :=
  aliceY s t i / t

/-- Algorithm 4.7.1, initialization: `aliceX s t 0 = s`, the source's `x₁ ← s`. -/
theorem aliceX_zero (s t : ℕ) : aliceX s t 0 = s :=
  sorry

/-- Algorithm 4.7.1, loop step: `aliceX s t (i + 1) = 10 * aliceX s t i % t`, the source's
`x_{i+1} ← yᵢ mod t` with `yᵢ = 10 xᵢ`. -/
theorem aliceX_succ (s t i : ℕ) : aliceX s t (i + 1) = 10 * aliceX s t i % t :=
  sorry

/-- Algorithm 4.7.1: `aliceY s t i = 10 * aliceX s t i`, the source's `yᵢ ← 10 xᵢ`. -/
theorem aliceY_eq (s t i : ℕ) : aliceY s t i = 10 * aliceX s t i :=
  sorry

/-- Algorithm 4.7.1: `aliceZ s t i = aliceY s t i / t`, the source's `zᵢ ← ⌊yᵢ / t⌋`. -/
theorem aliceZ_eq (s t i : ℕ) : aliceZ s t i = aliceY s t i / t :=
  sorry

/-- Algorithm 4.7.1, the source's correctness observation for the state sequence:
`aliceX s t i = 10 ^ i * s % t` is the source's `xᵢ = 10 ^ (i - 1) s mod t`, in zero-indexed form
(`aliceX s t i` is `x_{i+1}`). -/
theorem aliceX_eq_mod (s t i : ℕ) (hst : s < t) : aliceX s t i = 10 ^ i * s % t :=
  sorry

/-- Algorithm 4.7.1, the source's correctness observation for the emitted digits:
`aliceZ s t i = ⌊10 ^ (i + 1) * s / t⌋ % 10` is the source's `zᵢ = ⌊10 xᵢ / t⌋` after substituting
`xᵢ = 10 ^ (i - 1) s mod t`, in zero-indexed form. -/
theorem aliceZ_eq_digit (s t i : ℕ) (hst : s < t) : aliceZ s t i = 10 ^ (i + 1) * s / t % 10 :=
  sorry

end DigitExpansion

end
