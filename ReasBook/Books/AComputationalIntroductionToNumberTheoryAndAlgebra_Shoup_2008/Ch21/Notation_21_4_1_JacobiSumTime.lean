/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs

/-! The genuine iterated-length quasipolynomial cost predicate.
The finite-input 8c specialization below enlarges its constant over a
finite domain. Its proof must not use the source's erroneous uniform
iterated-length bound of 8; the safe bound is 9, as recorded in the main. -/

public section

namespace AKS

/-- `AKS.IsJacobiSumTime ops`: the operation count `ops` is bounded by
`C · len(n)^(c · len(len(len(n))))` eventually, for some constant `c > 0`. This is the source's
`O(len(n)^(c · len(len(len(n)))))` bound for the Adleman–Pomerance–Rumely Jacobi sum test, expressed
as `=O[atTop]` for the explicit operation count `ops`. -/
def IsJacobiSumTime (ops : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ (fun n : ℕ ↦ (ops n : ℝ)) =O[Filter.atTop]
    fun n : ℕ ↦ (Nat.size n : ℝ) ^ (c * Nat.size (Nat.size (Nat.size n)))

/-- Unfolding specification of `AKS.IsJacobiSumTime`: `ops` runs in Jacobi sum time exactly when
there is a positive natural constant `c` with
`ops = O(len(n)^(c · len(len(len(n)))))` as `n → ∞`. -/
theorem isJacobiSumTime_iff (ops : ℕ → ℕ) :
    IsJacobiSumTime ops ↔
      ∃ c : ℕ, 0 < c ∧ (fun n : ℕ ↦ (ops n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (Nat.size n : ℝ) ^ (c * Nat.size (Nat.size (Nat.size n))) :=
  sorry

/-- The explicit-constant form of the Jacobi sum time bound: `ops` runs in Jacobi sum time exactly
when some `c > 0` and `C > 0` satisfy `ops n ≤ C · len(n)^(c · len(len(len(n))))` eventually. -/
theorem isJacobiSumTime_iff_const (ops : ℕ → ℕ) :
    IsJacobiSumTime ops ↔
      ∃ c : ℕ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
        (ops n : ℝ) ≤ C * (Nat.size n : ℝ) ^ (c * Nat.size (Nat.size (Nat.size n))) :=
  sorry

/-- A finite-input specialization, allowing its own enlarged constant. -/
theorem IsJacobiSumTime.eightC {ops : ℕ → ℕ} (h : IsJacobiSumTime ops) :
    ∃ c : ℕ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Nat.size n < 2 ^ 256 →
      (ops n : ℝ) ≤ C * (Nat.size n : ℝ) ^ (8 * c) :=
  sorry

end AKS

public section

-- Finite-input specialization exposed by the module (self-contained signature check).
#check @AKS.IsJacobiSumTime.eightC

end
