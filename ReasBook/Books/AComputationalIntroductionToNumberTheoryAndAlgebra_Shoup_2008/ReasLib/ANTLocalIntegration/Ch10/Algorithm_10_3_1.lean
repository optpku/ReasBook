/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin

/-!
# Algorithm 10.3.1 (source §10.3.1): Algorithm MR

Source (Shoup, §10.3.1). Let `n` and `k` be integers with `n > 1` and `k ≥ 1`:

> **Algorithm MR.** On input `n, k`, do the following:
>
> 1. if `n = 2` then return `true`;
> 2. if `n` is even then return `false`;
> 3. repeat `k` times: `α ← Zₙ⁺`; if `α ∉ L′ₙ` return `false`;
> 4. return `true`.

The `k` rounds `α ← Zₙ⁺` are the `k` sampled residues carried by `αs : Fin k → ZMod n`; the set
`L′ₙ` and the deterministic core `millerRabin` are owned by
`Ch10.Algorithm_10_3_1_MillerRabin`. The three source branches are recorded below as the numbered
labeled clauses (1)–(3), and `millerRabin_eq_true_iff` (from the foundation module) recovers them
as a single characterization. The source's implementation `IsPrime(·) := MR(·, k)` is the bridge
lemma `millerRabin_isPrime`, which ties the procedure to the deterministic primality test slot of
the §9.4 `RP` setup.
-/

public section

namespace Ch10

/-- Algorithm 10.3.1 (1): the source's `if n = 2 then return true`. For input `n = 2` the
procedure `millerRabin` returns `true`, whatever round count `k` and sampled residues `αs`. -/
theorem millerRabin_two (k : ℕ) (αs : Fin k → ZMod 2) :
    millerRabin 2 k αs = true :=
  sorry

/-- Algorithm 10.3.1 (2): the source's `if n is even then return false`. If `2 ∣ n` and `n ≠ 2`,
the procedure `millerRabin` returns `false`, whatever round count `k` and sampled residues `αs`. -/
theorem millerRabin_even {n k : ℕ} (h2 : 2 ∣ n) (hn : n ≠ 2) (αs : Fin k → ZMod n) :
    millerRabin n k αs = false :=
  sorry

/-- Algorithm 10.3.1 (3): the source's `k`-round loop. If `n` is odd and `n ≠ 2`, the procedure
`millerRabin` returns `true` exactly when every one of the `k` sampled residues `αs i` lies in
`L′ₙ = millerRabinSet n`; a single round with `α ∉ L′ₙ` makes the whole procedure return
`false`. -/
theorem millerRabin_odd {n k : ℕ} (hodd : ¬ 2 ∣ n) (hn : n ≠ 2) (αs : Fin k → ZMod n) :
    millerRabin n k αs = true ↔ ∀ i, αs i ∈ millerRabinSet n :=
  sorry

/-- The source's implementation of the §9.4 primality-test slot: `IsPrime(·)` is `MR(·, k)`. On a
prime `n > 1` the procedure `millerRabin` returns `true`; on a composite input it may return
`true`, so the bridge records only the one-way soundness direction that the §9.4 `RP` analysis
consumes. -/
theorem millerRabin_isPrime {n k : ℕ} (hn : Nat.Prime n) (αs : Fin k → ZMod n)
    (hnonzero : ∀ i, αs i ≠ 0) :
    millerRabin n k αs = true :=
  sorry

end Ch10
