/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_4_FirstIteration
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime

/-!
# Algorithm MRS (source §10.3, Algorithm 10.3.3)

Source (Shoup, Algorithm 10.3.3): on input `n, k, s` with `n > 1`, `k ≥ 1`, and `s > 1`, the
procedure MRS tests each prime `p ≤ s` for divisibility of `n`: if such a `p` divides `n`, it
returns `true` when `p = n` and `false` otherwise; if no prime `p ≤ s` divides `n`, it performs `k`
Miller–Rabin rounds `α ← Zₙ⁺` and returns `true` exactly when every sampled `α` lies in `L′ₙ`.

The trial-division phase is the source's scan over the primes `p ≤ s`, the finite set
`Nat.primesLE s` of mathlib, and the Miller–Rabin tail is the existing owner `Ch10.millerRabin`;
`Ch10.passesTrialDivision s n` is the event that the scan finds no prime `p ≤ s` dividing `n`.
The procedure is explicit `Bool` data; the behavior lemmas below are the deferred `Prop`-valued
specification.
-/

public section

open Nat (primesLE)

namespace Ch10

/-- **Algorithm 10.3.3** (Shoup, Algorithm MRS): on `n, k, s : ℕ` with `2 ≤ n`, `1 ≤ k`, and
`2 ≤ s`, together with the realized residues `αs : Fin k → ZMod n` of the `k` random draws
`α ← Zₙ⁺`: the procedure scans the primes `p ≤ s`; if some such `p` divides `n`, it returns `true`
when `p ∈ Nat.primesLE s` and `p = n`, and `false` when a prime `p ≤ s` divides `n` with `p < n`;
if no prime `≤ s` divides `n`, it returns `millerRabin n k αs`, which is `true` exactly when all
sampled residues lie in `L′ₙ`. -/
def mrs (n k s : ℕ) (αs : Fin k → ZMod n) : Bool :=
  match ANTLocal.RandomPrime.firstSmallDivisor n s with
  | some p => decide (p = n)
  | none => millerRabin n k αs

/-- The source's `p = n` branch: when `n` is one of the primes `p ≤ s` scanned by the trial
division, Algorithm MRS returns `true` immediately, without any Miller–Rabin round. -/
theorem mrs_eq_true_of_mem_primesLE {n k s : ℕ} (hn : 2 ≤ n) (hs : n ∈ primesLE s)
    (αs : Fin k → ZMod n) :
    mrs n k s αs = true :=
  sorry

/-- The source's `p < n` branch: if a prime `p ≤ s` divides `n` while `p < n`, so that trial
division finds a proper prime divisor within the bound, Algorithm MRS returns `false`. -/
theorem mrs_eq_false_of_prime_dvd_lt {n k s p : ℕ} (hn : 2 ≤ n) (hp : p ∈ primesLE s)
    (hdvd : p ∣ n) (hlt : p < n) (αs : Fin k → ZMod n) :
    mrs n k s αs = false :=
  sorry

/-- The Miller–Rabin tail of Algorithm MRS: when no prime `p ≤ s` divides `n`, the trial division
finds nothing, so the procedure returns exactly the verdict `millerRabin n k αs` of the `k` rounds
on the realized residues. -/
theorem mrs_eq_millerRabin_of_passesTrialDivision {n k s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hpass : passesTrialDivision s n) (αs : Fin k → ZMod n) :
    mrs n k s αs = millerRabin n k αs :=
  sorry

/-- Acceptance characterization of Algorithm MRS, including both trial-division branches: MRS
accepts `n` exactly when `n` is a prime within the trial bound `s`, or when no prime `≤ s` divides
`n` and the Miller–Rabin rounds accept the realized residues. -/
theorem mrs_eq_true_iff {n k s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (αs : Fin k → ZMod n) :
    mrs n k s αs = true ↔
      n ∈ primesLE s ∨ (passesTrialDivision s n ∧ millerRabin n k αs = true) :=
  sorry

/-- Acceptance of Algorithm MRS on the short-input domain `n ≤ s`: a candidate is accepted exactly
when it is a prime `p ≤ s` scanned by the trial division, i.e. `n ∈ Nat.primesLE s`. (For `n ≤ s`,
the Miller–Rabin phase is never reached.) The hypothesis `2 ≤ n` makes the `p = n` branch the only accepting one. A composite has a smaller prime divisor. -/
theorem mrs_eq_true_iff_of_le (hn : 2 ≤ n) (hns : n ≤ s) (αs : Fin k → ZMod n) :
    mrs n k s αs = true ↔ n ∈ primesLE s :=
  sorry

/-- Rejection characterization of MRS on the short-input domain `n ≤ s` (with `2 ≤ n`): the
procedure returns `false` exactly when `n` is not a prime within the trial bound, i.e. when some
prime `p ≤ s` divides `n` with `p < n`. -/
theorem mrs_eq_false_iff_of_le (hn : 2 ≤ n) (hns : n ≤ s) (αs : Fin k → ZMod n) :
    mrs n k s αs = false ↔ ¬ n ∈ primesLE s :=
  sorry

/-- The source's remark that `MRS(n, k, 2)` agrees with `MR(n, k)` on odd inputs: for odd `n ≥ 3`,
trial division by `s = 2` finds the prime divisor `2` only if `n` is even, so the Miller–Rabin
phase is always reached and `mrs n k 2 αs = millerRabin n k αs`. (For even `n > 2` the source's
trial division returns `false` before any Miller–Rabin round.) -/
theorem mrs_eq_millerRabin_of_two_le {n k : ℕ} (hn : 2 < n) (hodd : ¬ 2 ∣ n)
    (αs : Fin k → ZMod n) :
    mrs n k 2 αs = millerRabin n k αs :=
  sorry

/-- Acceptance of the special input `s = 2`: for odd `n ≥ 3`, `MRS(n, k, 2)` accepts exactly when
the Miller–Rabin procedure `MR(n, k)` accepts the realized residues. -/
theorem mrs_eq_true_iff_millerRabin_of_two_le {n k : ℕ} (hn : 2 < n) (hodd : ¬ 2 ∣ n)
    (αs : Fin k → ZMod n) :
    mrs n k 2 αs = true ↔ millerRabin n k αs = true :=
  sorry

end Ch10
