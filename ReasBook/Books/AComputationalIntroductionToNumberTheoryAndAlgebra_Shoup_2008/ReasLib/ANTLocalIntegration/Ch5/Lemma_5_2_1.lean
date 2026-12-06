/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Sqrt

/-!
# Lemma 5.2.1

Shoup, Lemma 5.9. Let `m ≥ 3` and `N := (2 * m choose m)`, which is mathlib's
`Nat.centralBinom m`. For all primes `p`:

* (5.2) `p ^ v_p(N) ≤ 2 * m`;
* (5.3) if `p > sqrt (2 * m)`, then `v_p(N) ≤ 1`;
* (5.4) if `2 * m / 3 < p ≤ m`, then `v_p(N) = 0`;
* (5.5) if `m < p < 2 * m`, then `v_p(N) = 1`.

Here `v_p(N)` is the prime multiplicity `(Nat.centralBinom m).factorization p`,
which equals `padicValNat p (Nat.centralBinom m)` for prime `p` by `Nat.factorization_def`.
The rational condition `2 * m / 3 < p` of (5.4) is stated as the equivalent natural
inequality `2 * m < 3 * p`.
-/

@[expose] public section

namespace Nat

/-- Lemma 5.2.1 (1): Shoup Lemma 5.9, clause (5.2). For `m ≥ 3` and every prime `p`, the prime
power `p ^ v_p(N)` dividing `N = (2 * m choose m)` is at most `2 * m`, where `v_p(N)` is the
prime multiplicity `(Nat.centralBinom m).factorization p`. -/
theorem centralBinom_factorization_prime_pow_le_two_mul
    (m p : ℕ) (hm : 3 ≤ m) (hp : p.Prime) :
    p ^ (centralBinom m).factorization p ≤ 2 * m :=
  by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)

/-- Lemma 5.2.1 (2): Shoup Lemma 5.9, clause (5.3). For `m ≥ 3` and every prime
`p > sqrt (2 * m)`, the prime multiplicity `v_p(N) = (Nat.centralBinom m).factorization p` is at
most `1`. -/
theorem centralBinom_factorization_le_one_of_sqrt_lt
    (m p : ℕ) (hm : 3 ≤ m) (hp : p.Prime) (hs : Nat.sqrt (2 * m) < p) :
    (centralBinom m).factorization p ≤ 1 :=
  by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hs)

/-- Lemma 5.2.1 (3): Shoup Lemma 5.9, clause (5.4). For `m ≥ 3` and every prime `p` with
`2 * m / 3 < p ≤ m` (in natural arithmetic, `2 * m < 3 * p` and `p ≤ m`), the prime
multiplicity `v_p(N) = (Nat.centralBinom m).factorization p` vanishes. -/
theorem centralBinom_factorization_eq_zero_of_two_mul_lt_three_mul
    (m p : ℕ) (hm : 3 ≤ m) (hp : p.Prime) (hlo : 2 * m < 3 * p) (hhi : p ≤ m) :
    (centralBinom m).factorization p = 0 :=
  by
    exact Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hhi hlo

/-- Lemma 5.2.1 (4): Shoup Lemma 5.9, clause (5.5). For `m ≥ 3` and every prime `p` with
`m < p < 2 * m`, the prime multiplicity `v_p(N) = (Nat.centralBinom m).factorization p` is
exactly `1`. -/
theorem centralBinom_factorization_eq_one_of_lt_two_mul
    (m p : ℕ) (hm : 3 ≤ m) (hp : p.Prime) (hlo : m < p) (hhi : p < 2 * m) :
    (centralBinom m).factorization p = 1 :=
  by
    have hpm : 2 * m < p ^ 2 := calc
      2 * m < 2 * p := by omega
      _ ≤ p * p := Nat.mul_le_mul_right p hp.two_le
      _ = p ^ 2 := (pow_two p).symm
    have hlog : Nat.log p (2 * m) = 1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by simpa only [pow_one] using hhi.le) hpm
    rw [Nat.centralBinom_eq_two_mul_choose,
      Nat.factorization_choose hp (by omega : m ≤ 2 * m) (Nat.lt_succ_self (Nat.log p (2 * m)))]
    rw [hlog, show 2 * m - m = m by omega, show Finset.Ico (1 : ℕ) (1 + 1) = {1} by decide]
    have hpmm : p ≤ m + m := by omega
    simp [Finset.filter_singleton, Nat.mod_eq_of_lt hlo, hpmm]

end Nat

end
