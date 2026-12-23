/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Data.Nat.Fib

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_3_extra_1.lean
Chapter02 Definition 2.3-extra-1 uses the shifted sequence `k ↦ Nat.fib (k + 1)`,
where `Nat.fib` is the canonical Fibonacci sequence used in Chapter 2. -/
#check (Nat.fibSucc : ℕ → ℕ)

#check (Nat.fibSucc_eq_fib_add_one : ∀ k : ℕ, Nat.fibSucc k = Nat.fib (k + 1))

/- The shifted Fibonacci sequence takes the value `1` at indices `0` and `1`. -/
#check (Nat.fib_one : Nat.fibSucc 0 = 1)
#check (Nat.fib_two : Nat.fibSucc 1 = 1)

#check (Nat.fibSucc_recurrence : ∀ (k : ℕ) (_ : 1 ≤ k),
  Nat.fibSucc (k + 1) = Nat.fibSucc k + Nat.fibSucc (k - 1))

/-- The shifted Fibonacci sequence satisfies the Fibonacci recurrence in the canonical
`k + 2` form. -/
theorem Nat.fibSucc_add_two (k : ℕ) :
    Nat.fibSucc (k + 2) = Nat.fibSucc k + Nat.fibSucc (k + 1) :=
  Nat.fib_add_two (n := k + 1)
