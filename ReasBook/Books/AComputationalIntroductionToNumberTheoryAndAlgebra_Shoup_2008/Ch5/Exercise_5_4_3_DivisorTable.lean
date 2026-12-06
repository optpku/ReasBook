/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Nat

/-- The number of positive divisors of `k`, computed from its prime factorization as `∏ (e + 1)`
over the exponents `e` of `k.factorization`. This is the source's `τ(k)` as explicit non-Prop data,
so the table's value side does not depend on `sorryAx`. It agrees with the canonical `sigma 0` by
`Nat.divisorCount_eq_sigma_zero`. -/
noncomputable def divisorCount (k : ℕ) : ℕ :=
  if k = 0 then 0 else k.factorization.prod (fun _ e ↦ e + 1)

/-- Bridge for `Nat.divisorCount`: the multiplicative characterization `∏ (e + 1)` of the prime
factorization computes the canonical divisor-count `sigma 0 k = #k.divisors`, the source's `τ(k)`. -/
theorem divisorCount_eq_sigma_zero (k : ℕ) :
    divisorCount k = ArithmeticFunction.sigma 0 k :=
  sorry

/-- The source's `τ(k)`: the number of positive divisors of `k`, owned as the named public def
`Nat.tau` and identified with mathlib's canonical `ArithmeticFunction.sigma 0` (so `#k.divisors`).
The corner `τ 0 = 0` matches `sigma 0 0 = 0`; the table statements only visit `k ≥ 1`. -/
noncomputable def tau (k : ℕ) : ℕ :=
  ArithmeticFunction.sigma 0 k

/-- Defining identity of `Nat.tau`: the source's `τ(k)` is `sigma 0 k`, i.e. the number of positive
divisors `#k.divisors`. This exposes τ's canonical mathlib owner for downstream rewriting. -/
theorem tau_eq_sigma_zero (k : ℕ) : tau k = ArithmeticFunction.sigma 0 k :=
  rfl

/-- Source value bound: for `k ≥ 1` the number of positive divisors of `k` is at most `k`, since
every divisor of `k` lies in `1, …, k`. This is the elementary bound underlying the value accounting
of any divisor-count table. -/
theorem tau_le_self (k : ℕ) (hk : 0 < k) : tau k ≤ k :=
  sorry

/-- Source value bound tying τ to the source's `len`: for `k ≥ 1` the number of positive divisors of
`k` is strictly less than `2 ^ Nat.size k`, where `Nat.size k` is the binary length `len(k)`. This is
the bridge between the table's values and the bit-length parameter of the `O(n · len n)` bound. -/
theorem tau_lt_two_pow_size (k : ℕ) (hk : 0 < k) : tau k < 2 ^ Nat.size k :=
  sorry

/-- The output object of the source's algorithm: for each input `n`, `table n k` is the value
emitted at slot `k` of the divisor-count table and `slots n` is the announced number of occupied
slots; the defining field `value_eq` records that on every occupied slot the emitted value is `τ(k)`,
the number of positive divisors of `k`. The table values are explicit non-Prop data, so this owner
carries the source's output rather than a proof obligation. -/
structure DivisorCountTable where
  /-- The value emitted at slot `k` on input `n`. -/
  table : ℕ → ℕ → ℕ
  /-- The announced number of occupied slots on input `n`. -/
  slots : ℕ → ℕ
  /-- Correctness of the table: on every occupied slot `1 ≤ k ≤ slots n`, the emitted value is the
  divisor count `τ(k)`. -/
  value_eq : ∀ n k, 0 < k → k ≤ slots n → table n k = tau k

/-- For each potential divisor d, increment the slots for its multiples up to n.
The second output counts initialization, divisor-loop steps, and slot updates. -/
def divisorCountTableRun (n : ℕ) : Array ℕ × ℕ := Id.run do
  let mut counts := Array.replicate (n + 1) 0
  let mut work := n + 1
  for d in [1 : n + 1] do
    work := work + 1
    for j in [1 : n / d + 1] do
      let k := d * j
      counts := counts.set! k (counts[k]! + 1)
      work := work + 1
  return (counts, work)

def divisorCountTable : DivisorCountTable where
  table n k := (divisorCountTableRun n).1[k]!
  slots n := n
  value_eq := by sorry

/-- Source-correctness characterization for a `DivisorCountTable`: on an occupied slot `k < slots n`
the emitted value is `τ(k)` exactly when it is the canonical number of positive divisors
`sigma 0 k`. This exposes the table's correctness against mathlib's divisor-count owner. -/
theorem DivisorCountTable.correct_iff (T : DivisorCountTable) (n k : ℕ) (hpos : 0 < k) (hk : k ≤ T.slots n) :
    T.table n k = tau k ↔ T.table n k = ArithmeticFunction.sigma 0 k :=
  sorry

/-- Value-computation companion for a `DivisorCountTable`: every occupied slot holds the divisor
count `τ(k)`. This is the projection of the structure's correctness field into a usable form. -/
theorem DivisorCountTable.value_computes (T : DivisorCountTable) (n k : ℕ)
    (hpos : 0 < k) (hk : k ≤ T.slots n) :
    T.table n k = tau k :=
  T.value_eq n k hpos hk

/-- The source's per-input running-time bound as an unbundled predicate on a chosen operation-count
function `time`: there is a positive constant `C` with `time n ≤ C · (n · len(n))` for every `n ≥ 1`,
where `len(n)` is the bit length `Nat.size n`. This is the source's `O(n · len(n))` in explicit-
constant form, the quantity a divisor-count algorithm must meet. -/
def DivisorCountTable.CostBoundedBy (time : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → time n ≤ C * (n * Nat.size n)

/-- Unfolding companion for `DivisorCountTable.CostBoundedBy`: the bound holds exactly when some
positive constant `C` makes `time n ≤ C · (n · len(n))` for all `n ≥ 1`. This exposes the
constant and the conjuncts for downstream `rw`/`apply`. -/
theorem DivisorCountTable.costBoundedBy_iff (time : ℕ → ℕ) :
    DivisorCountTable.CostBoundedBy time ↔
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → time n ≤ C * (n * Nat.size n) :=
  sorry

/-- Source-correctness predicate for a `DivisorCountTable`: the announced domain is exactly the
source's `k = 1, …, n` (`slots = fun n ↦ n`) and every occupied slot holds the divisor count `τ(k)`
(`table n k = τ(k)` for `1 ≤ k ≤ n`, i.e. `0 < k` and `k ≤ slots n`). This groups the table's
value-correctness content into one named, downstream-usable predicate. -/
def DivisorCountTable.IsCorrect (T : DivisorCountTable) : Prop :=
  T.slots = (fun n : ℕ ↦ n) ∧
    ∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → k ≤ n → T.table n k = tau k

/-- Unfolding companion for `DivisorCountTable.IsCorrect`: the predicate holds exactly when the
announced domain is `slots n = n` and every occupied slot holds `τ(k)` for `1 ≤ k ≤ n`. -/
theorem DivisorCountTable.isCorrect_iff (T : DivisorCountTable) :
    T.IsCorrect ↔
      (T.slots = (fun n : ℕ ↦ n) ∧
        ∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → k ≤ n → T.table n k = tau k) :=
  sorry

end Nat

end
