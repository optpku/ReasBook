/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Exercise 10.1.3 — a Fermat criterion for `2p + 1`

Source (Shoup, §10.3, Exercise 10.3, PDF page 311): for a prime `p`, the number `n := 2p + 1`
is prime if and only if `2^(n - 1) ≡ 1 (mod n)`. The congruence is stated in the residue ring
as `(2 : ZMod (2*p+1)) ^ (2*p) = 1`, since `n - 1 = 2p`.
-/

namespace Ch10

/-- Exercise 10.1.3: for a prime `p` with `n := 2*p + 1`, `n` is prime if and only if
`2^(n-1) ≡ 1 (mod n)`, i.e. `(2 : ZMod (2*p+1)) ^ (2*p) = 1`. -/
public theorem exercise_10_1_3_iff (p : ℕ) (hp : Nat.Prime p) :
    Nat.Prime (2 * p + 1) ↔ (2 : ZMod (2 * p + 1)) ^ (2 * p) = 1 := sorry

/-- Exercise 10.1.3, forward direction: if `n := 2*p + 1` is prime (with `p` prime), then
`2^(n-1) ≡ 1 (mod n)`. -/
public theorem exercise_10_1_3_forward (p : ℕ) (hp : Nat.Prime p)
    (hprime : Nat.Prime (2 * p + 1)) : (2 : ZMod (2 * p + 1)) ^ (2 * p) = 1 := sorry

/-- Exercise 10.1.3, converse direction: if `2^(n-1) ≠ 1 (mod n)` for `n := 2*p + 1` with `p`
prime, then `n` is not prime. -/
public theorem exercise_10_1_3_not_prime_of_pow_ne_one (p : ℕ) (hp : Nat.Prime p)
    (h : (2 : ZMod (2 * p + 1)) ^ (2 * p) ≠ 1) : ¬ Nat.Prime (2 * p + 1) := sorry

end Ch10
