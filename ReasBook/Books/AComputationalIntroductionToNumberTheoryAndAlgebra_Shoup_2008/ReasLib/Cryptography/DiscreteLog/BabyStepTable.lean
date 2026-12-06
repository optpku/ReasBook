/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Cryptography.DiscreteLog.Problem
public import Mathlib.Data.ZMod.Units

/-!
# The baby-step table of the baby-step/giant-step method

Given a base `γ` in `(ZMod p)ˣ` and a bound `m`, the baby-step table is the total function
`(ZMod p)ˣ → Option (Fin m)` that stores the index `i` at the key `γ ^ i` for `0 ≤ i < m` and
stores `none` at every other key. The canonical table is `babyStepTable`; the full source
specification is the proposition `IsBabyStepTable`, which every table constructed by storing the
baby steps satisfies.
-/

public section

namespace ReasLib.DiscreteLog

/-- The baby-step lookup table for the base `P.γ` with bound `m`: the entry at `β` is `some i`
when `β = γ ^ i` for some `i < m`, and `none` at a non-key. The stored indices are the range
`{0, …, m-1}`, represented as `Fin m`. -/
noncomputable def babyStepTable (P : DiscreteLogProblem) (m : ℕ) :
    (ZMod P.p)ˣ → Option (Fin m) :=
  fun β ↦
    if h : ∃ i : Fin m, P.γ ^ (i : ℕ) = β then
      some (Classical.choose h)
    else none

/-- `IsBabyStepTable P m T` is the specification of a baby-step table for the base `P.γ` with
bound `m`: every stored index lies below `m`, the entry at `β` is `some i` exactly when
`γ ^ i = β`, and the index `i` is stored at the key `γ ^ i` for every `i < m`. -/
structure IsBabyStepTable (P : DiscreteLogProblem) (m : ℕ)
    (T : (ZMod P.p)ˣ → Option (Fin m)) : Prop where
  /-- The table only stores indices in the range `{0, …, m-1}`. -/
  index_bound : ∀ (β : (ZMod P.p)ˣ) (i : Fin m), T β = some i → (i : ℕ) < m
  /-- The table maps `β` to `i` exactly when `γ ^ i = β`. -/
  spec : ∀ (β : (ZMod P.p)ˣ) (i : Fin m), T β = some i ↔ P.γ ^ (i : ℕ) = β
  /-- The index `i` is stored at the key `γ ^ i` for every `i < m`. -/
  stored : ∀ i : Fin m, T (P.γ ^ (i : ℕ)) = some i

/-- Assemble a baby-step table specification from its three clauses: the range condition on the
stored indices, the lookup relation `T β = some i ↔ γ ^ i = β`, and the storing rule
`T (γ ^ i) = some i` for every `i < m`. -/
def mkIsBabyStepTable {P : DiscreteLogProblem} {m : ℕ} {T : (ZMod P.p)ˣ → Option (Fin m)}
    (hind : ∀ (β : (ZMod P.p)ˣ) (i : Fin m), T β = some i → (i : ℕ) < m)
    (hspec : ∀ (β : (ZMod P.p)ˣ) (i : Fin m), T β = some i ↔ P.γ ^ (i : ℕ) = β)
    (hstored : ∀ i : Fin m, T (P.γ ^ (i : ℕ)) = some i) :
    IsBabyStepTable P m T :=
  ⟨hind, hspec, hstored⟩

/-- Normal form of the baby-step table: at `β` it returns the witness index of the membership
test `∃ i < m, γ ^ i = β`, and `none` at a non-key. -/
theorem babyStepTable_def (P : DiscreteLogProblem) (m : ℕ) (β : (ZMod P.p)ˣ)
    (h : ∃ i : Fin m, P.γ ^ (i : ℕ) = β) :
    babyStepTable P m β = some (Classical.choose h) :=
  sorry

/-- The baby-step table stores the index `i` at the key `γ ^ i` whenever `m * m ≥ P.q`. -/
theorem babyStepTable_stored (P : DiscreteLogProblem) (m : ℕ) (hm : m * m ≥ P.q)
    (i : Fin m) :
    babyStepTable P m (P.γ ^ (i : ℕ)) = some i :=
  sorry

/-- The lookup relation for the baby-step table: `T β = some i` exactly when `γ ^ i = β`,
whenever `m * m ≥ P.q`. -/
theorem babyStepTable_mem (P : DiscreteLogProblem) (m : ℕ) (hm : m * m ≥ P.q)
    (β : (ZMod P.p)ˣ) (i : Fin m) :
    babyStepTable P m β = some i ↔ P.γ ^ (i : ℕ) = β :=
  sorry

/-- The baby-step table only stores indices in the range `{0, …, m-1}`. -/
theorem babyStepTable_index_bound (P : DiscreteLogProblem) (m : ℕ)
    (β : (ZMod P.p)ˣ) (i : Fin m) :
    babyStepTable P m β = some i → (i : ℕ) < m :=
  sorry

/-- A value is a key of the baby-step table exactly when it is a baby step `γ ^ i` with
`i < m`. -/
theorem babyStepTable_isSome_iff (P : DiscreteLogProblem) (m : ℕ) (hm : m * m ≥ P.q)
    (β : (ZMod P.p)ˣ) :
    (babyStepTable P m β).isSome ↔ ∃ i : Fin m, P.γ ^ (i : ℕ) = β :=
  sorry

/-- When `m * m ≥ P.q`, the baby-step table satisfies the baby-step table specification. -/
theorem isBabyStepTable_babyStepTable (P : DiscreteLogProblem) (m : ℕ) (hm : m * m ≥ P.q) :
    IsBabyStepTable P m (babyStepTable P m) :=
  sorry

/-- The lookup relation exposed by an arbitrary table satisfying the baby-step specification. -/
theorem IsBabyStepTable.mem {P : DiscreteLogProblem} {m : ℕ}
    {T : (ZMod P.p)ˣ → Option (Fin m)} (h : IsBabyStepTable P m T) (β : (ZMod P.p)ˣ)
    (i : Fin m) : T β = some i ↔ P.γ ^ (i : ℕ) = β :=
  h.spec β i

/-- The storing clause exposed by an arbitrary table satisfying the baby-step specification. -/
theorem IsBabyStepTable.stored_eq {P : DiscreteLogProblem} {m : ℕ}
    {T : (ZMod P.p)ˣ → Option (Fin m)} (h : IsBabyStepTable P m T) (i : Fin m) :
    T (P.γ ^ (i : ℕ)) = some i :=
  h.stored i

end ReasLib.DiscreteLog

end
