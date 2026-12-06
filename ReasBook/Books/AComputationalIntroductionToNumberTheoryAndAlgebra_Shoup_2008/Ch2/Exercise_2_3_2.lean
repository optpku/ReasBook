/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ModDivFiber

/-!
# Exercise 2.3.2: counting the residues with a prescribed high block

Let `p` be a prime and `a, b, c, e` integers with `e > 0`, `a ≢ 0 (mod p^(e+1))`, and
`0 ≤ c < p^e`. The number `N` of integers `z ∈ {0, …, p^(2e) - 1}` with
`⌊(((a * z + b) mod p^(2e)) / p^e)⌋ = c` should equal `p^e`.

The reusable count `Nat.modDivFiberCount` and the theorem are owned by
`ReasLib/NumberTheory/ModDivFiber.lean`; this file records the source-facing statement.
-/

/- Exercise 2.3.2: for a prime `p`, positive `e`, and integers `a, b, c` with `p^(e+1) ∤ a` and
`0 ≤ c < p^e`, exactly `p^e` of the `z ∈ {0, …, p^(2e) - 1}` satisfy
`⌊(((a * z + b) mod p^(2e)) / p^e)⌋ = c`. -/
#check (Nat.modDivFiberCount_eq_primePow :
  ∀ (p e : ℕ) (a b c : ℤ), p.Prime → 0 < e → 0 ≤ c → ¬ (p : ℤ) ^ (e + 1) ∣ a →
    c < (p : ℤ) ^ e → Nat.modDivFiberCount (p ^ (2 * e)) (p ^ e) a b c = p ^ e)

-- Companion declarations of the reusable count owner.
#check (Nat.modDivFiber : ℕ → ℕ → ℤ → ℤ → ℤ → Finset ℕ)
#check (Nat.modDivFiberCount : ℕ → ℕ → ℤ → ℤ → ℤ → ℕ)
#check (Nat.mem_modDivFiber :
  ∀ {n q : ℕ} {a b c : ℤ} {z : ℕ},
    z ∈ Nat.modDivFiber n q a b c ↔ z < n ∧ ((a * (z : ℤ) + b) % (n : ℤ)) / (q : ℤ) = c)
#check (Nat.modDivFiberCount_eq_count :
  ∀ (n q : ℕ) (a b c : ℤ), Nat.modDivFiberCount n q a b c =
    Nat.count (fun z ↦ ((a * (z : ℤ) + b) % (n : ℤ)) / (q : ℤ) = c) n)
