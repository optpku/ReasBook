/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The standard index sets `I_m = {0, …, m − 1}`

The source fixes, for each positive integer `m`, the notation `I_m` for the set
`{0, …, m − 1}` of the first `m` natural numbers. This is the canonical owner of that
reusable vocabulary: `I m` is the `Finset ℕ` of natural numbers below `m`, delivered by
`Finset.range m`, together with the standard `Ico` spelling `Finset.Ico 0 m` that exhibits the
source's closed-endpoint range `0 ≤ x ≤ m − 1`.

The declarations here are foundation-level: later items in the chapter (the Chinese remainder map
`I_n ≃ I_{n₁} × ⋯ × I_{n_k}`, the age-guessing game on `I_3 × I_4 × I_5`, and their residue-range
arithmetic) import this module directly instead of restating `{0, …, m − 1}`.
-/

public section

/-- The source's index set `I_m = {0, …, m − 1}` for each positive integer `m`: the finite set of
the first `m` natural numbers, owned by `Finset.range m`. The positivity of `m` is the
nonemptiness of `I_m` and is recorded separately as `I_nonempty`. -/
def I (m : ℕ) : Finset ℕ :=
  Finset.range m

/-- The defining membership criterion of `I_m`: a natural number `x` lies in `I m` exactly when
`x ≤ m − 1`, i.e. `x < m`; the source's description `{0, …, m − 1}`. -/
theorem mem_I {m x : ℕ} : x ∈ I m ↔ x ≤ m - 1 :=
  sorry

/-- The source's closed-endpoint spelling of `I_m`: the range `{0, …, m − 1}` is the integral
interval `Finset.Ico 0 m`. -/
theorem I_eq_Ico (m : ℕ) : I m = Finset.Ico 0 m :=
  sorry

/-- The cardinality of the index set `I_m`: it has exactly `m` elements, so it may serve as a set
of representatives of the `m` residues modulo `m`. -/
theorem card_I (m : ℕ) : (I m).card = m :=
  sorry

/-- Nonemptiness of the index set `I_m` for a positive integer `m`: the source's range
`I_m = {0, …, m − 1}` contains `0` when `m ≥ 1`. -/
theorem I_nonempty {m : ℕ} (hm : 1 ≤ m) : (I m).Nonempty :=
  sorry

end
