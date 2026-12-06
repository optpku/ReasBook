/-
Authors: Yankun Wang
-/

module
public import Mathlib.Data.ZMod.Basic

public import Mathlib.Algebra.Divisibility.Basic

/-!
# Nontrivial divisors: the predicate "splits `n`"

Source (Shoup, Proposition 10.4.1): the probabilistic factoring algorithm "splits `n`" when it
outputs a nontrivial divisor `d` of `n` (a divisor with `1 < d < n`).

This module owns the reusable predicate `Ch10.splits n d` abbreviating that phrase, together with
its basic companion API (`splits_iff`, `splits_comm`, `splits_gcd`). It is the shared vocabulary
for the split-`n` arguments of §10.4 (Algorithms 10.4.1, 10.4.2, 10.4.5).

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- The source's phrase "`d` splits `n`": `d` is a nontrivial divisor of `n`, i.e. `d ∣ n` with
`1 < d` and `d < n`. -/
def splits (n d : ℕ) : Prop :=
  d ∣ n ∧ 1 < d ∧ d < n

/-- Companion characterization of `Ch10.splits`: for a positive `d`, `splits n d` is equivalent to
`d ∣ n`, `d ≠ 1`, and `d ≠ n`. -/
theorem splits_iff (n d : ℕ) (hd : 0 < d) :
    splits n d ↔ d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
  sorry

/-- `splits` is symmetric in `n` and `d` in the sense that `splits (p * q) p` and
`splits (p * q) q` hold together for coprime factors: a factor and its cofactor both split the
product. -/
theorem splits_comm {n d : ℕ} (h : splits n d) : splits n (n / d) :=
  sorry

/-- The gcd presentation of the source's split tests: when `1 < g`, `g < n`, and `g ∣ n`, the
greatest common divisor `Nat.gcd (a) n = g` splits `n`. This is the bridge used by the algorithm's
`gcd(rep(α), n)` and `gcd(rep(β) + 1, n)` steps. -/
theorem splits_gcd {n a g : ℕ} (hg : Nat.gcd a n = g) (h1 : 1 < g) (h2 : g < n) :
    splits n g :=
  sorry

end Ch10
