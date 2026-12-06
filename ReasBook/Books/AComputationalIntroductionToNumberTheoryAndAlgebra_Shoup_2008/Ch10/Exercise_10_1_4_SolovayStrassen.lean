/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic

/-!
# The Euler test of the Solovay–Strassen test (source Exercise 10.4)

Reusable primitives for `**Exercise 10.1.4.**` (Shoup, §10.3, Exercise 10.4). On input an odd
integer `n > 1` and a positive round count `k`, the algorithm draws `α₁, …, α_k ∈ Zₙ⁺`, computes
`β_i := eulerBeta n (α_i) = α_i ^ ((n - 1) / 2)`, and outputs `true` exactly when
`(β₁, …, β_k) ∈ {±1}^k` but `(β₁, …, β_k) ≠ (1, …, 1)`.

The mathematical core is the Euler test set `Ch10.eulerSet n = {α | α ^ ((n-1)/2) = ±1}` with its
`Bool`-valued `k`-round procedure `Ch10.eulerAccept`, which reproduces the source output rule. The
batch lemma `Ch10.passProbability_le_pow` transports the multiplicative cardinality inequality
`2 * |S| ≤ |G|` on a finite sample space `G` into the exact uniform probability bound
`(|S| / |G|) ^ k ≤ (1 / 2) ^ k`. The source's sample space is the concrete residue carrier
`G := ↥(millerRabinNonzero n) = Zₙ⁺`; the cardinality companions
`card_eulerSet_of_prime` and `card_eulerSet_mul_two_le_of_composite` (stated in the
source-facing target `Ch10/Exercise_10_1_4.lean`) feed this lemma.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {n : ℕ}

/-- The Euler test set of the Solovay–Strassen test (source Exercise 10.4):
`eulerSet n = {α : ZMod n | α ^ ((n - 1) / 2) = 1 ∨ α ^ ((n - 1) / 2) = -1}`, the residues whose
Euler power is one of `±1`. -/
def eulerSet (n : ℕ) : Set (ZMod n) :=
  {a | a ^ ((n - 1) / 2) = 1 ∨ a ^ ((n - 1) / 2) = -1}

/-- Membership specification of the Euler test set: `α ∈ eulerSet n` if and only if the Euler
power `α ^ ((n - 1) / 2)` equals `1` or `-1`. -/
theorem mem_eulerSet (a : ZMod n) :
    a ∈ eulerSet n ↔ a ^ ((n - 1) / 2) = 1 ∨ a ^ ((n - 1) / 2) = -1 :=
  Iff.rfl

/-- The source's `β_i := α_i ^ ((n - 1) / 2)`: the Euler power of the sampled residue `α`. -/
def eulerBeta (n : ℕ) (a : ZMod n) : ZMod n :=
  a ^ ((n - 1) / 2)

/-- Usability companion of `Ch10.eulerBeta`: `β = eulerBeta n α` is exactly the Euclidean-style
power `α ^ ((n - 1) / 2)`. -/
theorem eulerBeta_apply (a : ZMod n) :
    eulerBeta n a = a ^ ((n - 1) / 2) :=
  rfl

/-- Membership in the Euler test set in terms of the Euler power: `α ∈ eulerSet n` if and only if
`eulerBeta n α` is `1` or `-1`. -/
theorem mem_eulerSet_iff_eulerBeta (a : ZMod n) :
    a ∈ eulerSet n ↔ eulerBeta n a = 1 ∨ eulerBeta n a = -1 :=
  Iff.rfl

/-- The `k`-round Solovay–Strassen verdict (source Exercise 10.4) on a sample space `G` tested
through `test : G → ZMod n`, with the `k` sampled elements `αs : Fin k → G`: output `true` exactly
when every `test (αs i)` is `1` or `-1` ("the tuple is of the form `(±1, …, ±1)`") and some
`test (αs i)` is `-1` ("the tuple is not `(1, …, 1)`"). The source case is `G := ↥(Zₙ⁺)` with
`test := fun α ↦ eulerBeta n α`. -/
def eulerAccept (n : ℕ) {G : Type u} [DecidableEq (ZMod n)] (test : G → ZMod n) (k : ℕ)
    (αs : Fin k → G) : Bool :=
  decide (∀ i, test (αs i) = 1 ∨ test (αs i) = -1) && decide (∃ i, test (αs i) = -1)

/-- Verdict specification of the `k`-round procedure: `eulerAccept` returns `true` exactly when
the tuple `(test (αs i))ᵢ` consists of `±1`'s and is not all ones. -/
theorem eulerAccept_eq_true_iff {G : Type u} [DecidableEq (ZMod n)] (test : G → ZMod n) (k : ℕ)
    (αs : Fin k → G) :
    eulerAccept n test k αs = true ↔
      (∀ i, test (αs i) = 1 ∨ test (αs i) = -1) ∧ ∃ i, test (αs i) = -1 :=
  sorry

/-- Acceptance is exactly nonempty intersection with the Euler test set together with a `-1`
Euler power: for `k ≥ 1`, `eulerAccept` on the source's test `eulerBeta n` accepts the tuple `αs`
if and only if every sampled residue lies in `eulerSet n` and some `β_i` is `-1`. -/
theorem eulerAccept_eq_true_iff_mem_eulerSet [DecidableEq (ZMod n)] {k : ℕ} (hk : 1 ≤ k)
    (αs : Fin k → ZMod n) :
    eulerAccept n (eulerBeta n) k αs = true ↔
      (∀ i, αs i ∈ eulerSet n) ∧ ∃ i, eulerBeta n (αs i) = -1 :=
  sorry

/-- The all-ones tuple `(1, …, 1)` has Euler powers `(1, …, 1)`, so on it the procedure outputs
`false`: the source's exclusion of the tuple `(1, 1, …, 1)`. -/
theorem eulerAccept_allOnes (k : ℕ) [DecidableEq (ZMod n)] :
    eulerAccept n (eulerBeta n) k (fun _ : Fin k ↦ (1 : ZMod n)) = false :=
  sorry

variable {G : Type u}

/-- Uniform probability transport (source Exercise 10.4, both cases): if the acceptance set `S` of
a test on a finite sample space `G` satisfies the multiplicative bound `2 * |S| ≤ |G|`, then the
probability that `k` independent uniform samples all land in `S` is at most `(1 / 2) ^ k`, stated
exactly in `ℚ` as `(|S| / |G|) ^ k ≤ (1 / 2) ^ k`. The empty carrier is included (`0 ^ 0 = 1`). -/
theorem passProbability_le_pow {S : Set G} (hcard : 2 * Nat.card S ≤ Nat.card G)
    (k : ℕ) :
    ((Nat.card S : ℚ) / (Nat.card G : ℚ)) ^ k ≤ (1 / 2 : ℚ) ^ k :=
  sorry

end Ch10
