/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1_Splits

/-!
# Algorithm 10.4.2 (source §10.4): the deterministic core of the `n = p * q` factoring procedure

Source (Shoup, §10.4, special case `n = p * q` with `p`, `q` distinct primes congruent to `3` mod
`4`, `f = t * 2 ^ h` a non-zero multiple of the exponent of `(ZMod n)ˣ` with `t` odd): on the
sampled residue `α ← Zₙ⁺` the algorithm carries out

* `d ← gcd(rep(α), n)`; if `d ≠ 1` then output `d` and halt;
* `β ← α ^ t`; `d′ ← gcd(rep(β) + 1, n)`; if `d′ ∉ {1, n}` then output `d′` and halt;
* output "failure".

This module owns the computable owner `Ch10.algorithm_10_4_2` together with its specification
companions. The result is genuine computation data in `Type` (`Option ℕ`, reproducing the source's
two gcd branches and the failure fallthrough), not a predicate or an existential witness; `a.val`
is the source's canonical representative `rep(a)` (`0 ≤ rep(a) < n`). The analysis that the output
splits `n` with probability at least `1/2` is the source-facing content of Proposition 10.4.1 and
is deferred to the item file `Ch10/Algorithm_10_4_2.lean`.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- Algorithm 10.4.2: the deterministic core run on the modulus `n`, the odd part `t` of the
exponent multiple, and the sampled residue `α : ZMod n`. It computes `d := gcd(rep(α), n)` and, if
`d ≠ 1`, returns `some d`; otherwise it computes `β := α ^ t`, `d′ := gcd(rep(β) + 1, n)` and
returns `some d′` when `d′ ∉ {1, n}`; if neither branch yields a nontrivial divisor it returns
`none` (the source's "failure"). -/
def algorithm_10_4_2 (n t : ℕ) (α : ZMod n) : Option ℕ :=
  let d := Nat.gcd α.val n
  if d ≠ 1 then some d
  else
    let d' := Nat.gcd ((α ^ t).val + 1) n
    if d' = 1 ∨ d' = n then none else some d'

/-- Specification of `Ch10.algorithm_10_4_2`: the procedure returns `some d` exactly in the two
success branches — the first gcd branch `d = gcd(rep(α), n) ≠ 1`, or the second branch
`d = gcd(rep(α ^ t) + 1, n)` with `d ∉ {1, n}` — and returns `none` otherwise. -/
theorem algorithm_10_4_2_eq_some_iff (n t : ℕ) (α : ZMod n) (d : ℕ) :
    algorithm_10_4_2 n t α = some d ↔
      (d = Nat.gcd α.val n ∧ Nat.gcd α.val n ≠ 1) ∨
        (Nat.gcd α.val n = 1 ∧ d = Nat.gcd ((α ^ t).val + 1) n ∧
          d ≠ 1 ∧ d ≠ n) :=
  sorry

/-- Failure specification of `Ch10.algorithm_10_4_2`: the procedure returns `none` exactly when the
first gcd branch gives `gcd(rep(α), n) = 1` and the second branch gives a `d′` lying in
`{1, n}`, i.e. both gcd tests fail to split `n`. -/
theorem algorithm_10_4_2_eq_none_iff (n t : ℕ) (α : ZMod n) :
    algorithm_10_4_2 n t α = none ↔
      Nat.gcd α.val n = 1 ∧
        (Nat.gcd ((α ^ t).val + 1) n = 1 ∨ Nat.gcd ((α ^ t).val + 1) n = n) :=
  sorry

/-- The output contract of Algorithm 10.4.2: whenever the core procedure returns `some d`, that
`d` splits `n` in the sense of `Ch10.splits n d` (a non-trivial divisor `1 < d < n`). This is the
source's "outputs a non-trivial divisor of `n`" clause for a successful run. -/
theorem algorithm_10_4_2_mem_splits (n t : ℕ) (α : ZMod n) (d : ℕ)
    (hn : 1 < n) (hα : α ≠ 0) (hd : algorithm_10_4_2 n t α = some d) :
    splits n d :=
  sorry

end Ch10
