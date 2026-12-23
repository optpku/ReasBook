/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Algorithm_10_2_3

section

variable {n m : ℕ}

namespace SimplePenaltyFunctionMethod

/-- `method.doesNotTerminateFinitely` means that every stage `k ≥ 1` is reached, so Algorithm
10.2.3 never stops after finitely many stages. -/
def doesNotTerminateFinitely (method : SimplePenaltyFunctionMethod n m) : Prop :=
  ∀ k, 1 ≤ k → method.reached k

/-- `method.doesNotTerminateFinitely` unfolds to the source nontermination condition that every
stage `k ≥ 1` is reached. -/
theorem doesNotTerminateFinitely_iff
    (method : SimplePenaltyFunctionMethod n m) :
    method.doesNotTerminateFinitely ↔
      ∀ k, 1 ≤ k → method.reached k :=
  Iff.rfl

/-- If Algorithm 10.2.3 does not terminate finitely, then every stage `k ≥ 1` is reached. -/
theorem reached_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely) (k : ℕ) (hk : 1 ≤ k) :
    method.reached k :=
  method.doesNotTerminateFinitely_iff.mp hNoTerminate k hk

/-- If Algorithm 10.2.3 does not terminate finitely, then every reached stage `k ≥ 1` fails the
source stopping test. -/
theorem not_terminatedAt_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely) {k : ℕ} (hk : 1 ≤ k) :
    ¬ method.terminatedAt k := by
  have hreachedSucc : method.reached (k + 1) :=
    method.reached_of_doesNotTerminateFinitely hNoTerminate (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k))
  exact ((method.reached_succ_iff_not_terminatedAt hk).1 hreachedSucc).2

/-- Algorithm 10.2.3 does not terminate finitely exactly when every stage `k ≥ 1` fails the
source stopping test. -/
theorem doesNotTerminateFinitely_iff_forall_not_terminatedAt
    (method : SimplePenaltyFunctionMethod n m) :
    method.doesNotTerminateFinitely ↔
      ∀ k, 1 ≤ k → ¬ method.terminatedAt k := by
  constructor
  · intro h k hk
    exact method.not_terminatedAt_of_doesNotTerminateFinitely h hk
  · intro h k hk
    have hReachedAll : ∀ t : ℕ, method.reached (t + 1) := by
      intro t
      induction t with
      | zero =>
          simpa using method.reached_one
      | succ t ht =>
          have htk : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
          exact (method.reached_succ_iff_not_terminatedAt htk).2 ⟨ht, h (t + 1) htk⟩
    rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
    simpa [Nat.add_comm] using hReachedAll t

/-- Algorithm 10.2.3 does not terminate finitely exactly when every reached stage `k ≥ 1` fails
the source stopping test. -/
theorem doesNotTerminateFinitely_iff_forall_reached_not_terminatedAt
    (method : SimplePenaltyFunctionMethod n m) :
    method.doesNotTerminateFinitely ↔
      ∀ k, 1 ≤ k → method.reached k → ¬ method.terminatedAt k := by
  constructor
  · intro h k hk _hreached
    exact method.not_terminatedAt_of_doesNotTerminateFinitely h hk
  · intro h
    rw [method.doesNotTerminateFinitely_iff]
    intro k hk
    have hReachedAll : ∀ t : ℕ, method.reached (t + 1) := by
      intro t
      induction t with
      | zero =>
          simpa using method.reached_one
      | succ t ht =>
          have htk : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
          exact (method.reached_succ_iff_not_terminatedAt htk).2 ⟨ht, h (t + 1) htk ht⟩
    rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
    simpa [Nat.add_comm] using hReachedAll t

end SimplePenaltyFunctionMethod

end
