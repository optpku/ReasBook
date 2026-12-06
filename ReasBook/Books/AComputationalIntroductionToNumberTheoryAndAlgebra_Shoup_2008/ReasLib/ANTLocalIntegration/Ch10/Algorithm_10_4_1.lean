/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_4_2_Core
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1

/-!
# Algorithm 10.4.1 (source §10.4): the special case `n = p * q` with `p, q ≡ 3 (mod 4)`

Source (Shoup, §10.4, before the general Algorithm 10.4.2): let `n = p * q` with `p`, `q`
distinct primes both congruent to `3` mod `4`, and let `f = t * 2 ^ h` (`t` odd) be a non-zero
multiple of the exponent of `(ZMod n)ˣ`; so `f` is a non-zero common multiple of `p - 1` and
`q - 1`, and the algorithm is run on the odd part `t`. The probabilistic procedure samples
`α ← Zₙ⁺` (a non-zero residue), computes `d = gcd(rep(α), n)` (outputting `d` when `d ≠ 1`), then
`β = α ^ t` and `d′ = gcd(rep(β) + 1, n)` (outputting `d′` when `d′ ∉ {1, n}`), and otherwise
reports failure.

The two gcd branches are the deterministic core owned by `Ch10.algorithm_10_4_2` in
`Ch10/Algorithm_10_4_2_Core.lean`; this file adds the source's sampling step (a non-zero residue
selection) as the thin wrapper `Ch10.algorithm_10_4_1`, its specification companions, and the
labeled success-probability statement. The success probability is expressed as a finite event-count
bound on the source sample space `Zₙ⁺ = Ch10.millerRabinNonzero n`, using the
Proposition 10.4.1 owners
`Ch10.tPowerPreimage` (the source's `G = ρ⁻¹({±1})`) and
`Ch10.card_tPowerPreimage_mul_two_le`.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {p q n t : ℕ}

/-- Algorithm 10.4.1: one run of the special-case factoring procedure. The procedure samples a
non-zero residue `α : ZMod n`; the sample `α = 0` is rejected (failure, `none`), and otherwise the
deterministic core `Ch10.algorithm_10_4_2 n t α` is run, which computes `gcd(rep(α), n)` and, when
that is `1`, `gcd(rep(α ^ t) + 1, n)` as in the source. -/
def algorithm_10_4_1 (n t : ℕ) (α : ZMod n) : Option ℕ :=
  if α = 0 then none else algorithm_10_4_2 n t α

/-- Bridge from the sampled procedure to the deterministic core: for a non-zero sample `α`, an
`algorithm_10_4_1` run is exactly an `algorithm_10_4_2` run on the same modulus `n`, odd part `t`,
and residue `α`. -/
theorem algorithm_10_4_1_eq_algorithm_10_4_2 (n t : ℕ) (α : ZMod n) (hα : α ≠ 0) :
    algorithm_10_4_1 n t α = algorithm_10_4_2 n t α :=
  sorry

/-- Specification of `Ch10.algorithm_10_4_1`: the sampled procedure returns `some d` exactly on a
non-zero sample `α` on which the deterministic core `Ch10.algorithm_10_4_2` returns `some d`; by
`Ch10.algorithm_10_4_2_eq_some_iff` this means either `d = gcd(rep(α), n) ≠ 1` or
`gcd(rep(α), n) = 1` and `d = gcd(rep(α ^ t) + 1, n) ∉ {1, n}`. -/
theorem algorithm_10_4_1_eq_some_iff (n t : ℕ) (α : ZMod n) (d : ℕ) :
    algorithm_10_4_1 n t α = some d ↔ α ≠ 0 ∧ algorithm_10_4_2 n t α = some d :=
  sorry

/-- Output contract of Algorithm 10.4.1: whenever the sampled procedure returns `some d`, that `d`
splits `n` in the sense of `Ch10.splits n d`, i.e. `d ∣ n` with `1 < d < n`. -/
theorem algorithm_10_4_1_mem_splits (n t : ℕ) (α : ZMod n) (d : ℕ)
    (hn : 1 < n) (hd : algorithm_10_4_1 n t α = some d) :
    splits n d :=
  sorry

/-- The success event of Algorithm 10.4.1: the non-zero samples `α : ZMod n` on which the sampled
procedure succeeds, i.e. returns some value rather than `none` ("failure"). This is the concrete
subset of the source sample space `Zₙ⁺` whose size is compared with `n` in the success-probability
theorem. -/
def algorithm_10_4_1_goodSet (n t : ℕ) : Set (ZMod n) :=
  {α | α ≠ 0 ∧ (algorithm_10_4_1 n t α).isSome}

/-- Membership spec for the success event `Ch10.algorithm_10_4_1_goodSet`: `α` lies in the success
event exactly when `α ≠ 0` and the sampled procedure returns a value on `α`. -/
theorem mem_algorithm_10_4_1_goodSet (n t : ℕ) (α : ZMod n) :
    α ∈ algorithm_10_4_1_goodSet n t ↔ α ≠ 0 ∧ (algorithm_10_4_1 n t α).isSome :=
  sorry

/-- Algorithm 10.4.1 (success probability): for `n = p * q` with `p`, `q` distinct primes both
congruent to `3` mod `4`, and `t` odd with `(p - 1) / 2 ∣ t`, `(q - 1) / 2 ∣ t` (the odd part of
a non-zero multiple `f = t * 2 ^ h` of the exponent of `(ZMod n)ˣ`), a uniformly sampled
`α ← Zₙ⁺ = Ch10.millerRabinNonzero n` fails with probability at most `1/2`. Multiplicatively, the
failure event within the sample space `Zₙ⁺` has size at most `n / 2`:
`2 * |Zₙ⁺ \ Good| ≤ |ZMod n|`, where `Good = Ch10.algorithm_10_4_1_goodSet n t`; equivalently the
algorithm outputs a non-trivial divisor of `n` with probability at least `1/2`. -/
theorem algorithm_10_4_1_successProbability (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hn : n = p * q)
    (ht : Odd t) (hpt : (p - 1) / 2 ∣ t) (hqt : (q - 1) / 2 ∣ t) :
    2 * Set.ncard (millerRabinNonzero n \ algorithm_10_4_1_goodSet n t) ≤ Nat.card (ZMod n) - 1 :=
  sorry

/-- Companion success-count form of `Ch10.algorithm_10_4_1_successProbability`: under the same
hypotheses, at least half of the samples in `Zₙ⁺ = Ch10.millerRabinNonzero n` lie in the success
event `Good = Ch10.algorithm_10_4_1_goodSet n t`, i.e.
`|ZMod n| - 2 ≤ 2 * |Zₙ⁺ ∩ Good|` (absorbing the excluded sample `α = 0`). -/
theorem algorithm_10_4_1_successCount_ge (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hn : n = p * q)
    (ht : Odd t) (hpt : (p - 1) / 2 ∣ t) (hqt : (q - 1) / 2 ∣ t) :
    Nat.card (ZMod n) - 1 ≤
      2 * Set.ncard (millerRabinNonzero n ∩ algorithm_10_4_1_goodSet n t) :=
  sorry

end Ch10

-- Declarations for this item will be appended below by the statement pipeline.
