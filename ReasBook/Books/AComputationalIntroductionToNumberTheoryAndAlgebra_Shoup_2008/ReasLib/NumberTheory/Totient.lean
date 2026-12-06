/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Multiplicativity of Euler's totient over pairwise coprime families

For a finite family of nonzero natural numbers that is pairwise coprime on its index set, the
totient of the product is the product of the totients of the members. The two-factor case is
`Nat.totient_mul`.
-/

@[expose] public section

namespace Nat

universe u

/-- For a finite family `s` of nonzero natural numbers indexed by `t` that is pairwise coprime on
`t`, Euler's totient of the product `∏ i ∈ t, s i` equals the product `∏ i ∈ t, φ (s i)` of the
totients of its members. -/
theorem totient_prod_of_pairwise_coprime {ι : Type u} {s : ι → ℕ} {t : Finset ι}
    (hs : ∀ i ∈ t, s i ≠ 0) (pp : Set.Pairwise t (Function.onFun Coprime s)) :
    (∏ i ∈ t, s i).totient = ∏ i ∈ t, (s i).totient := by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul]
        · rw [ih]
          · intro i hi
            exact hs i (Finset.mem_insert_of_mem hi)
          · exact pp.mono (Finset.subset_insert a t)
        · apply Nat.Coprime.prod_right
          intro i hi
          exact pp (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))

/-- For natural numbers `m` and `n` that are not both zero, the totient of the product is the
product of the greatest common divisor with the totient of the least common multiple:
`(m * n).totient = m.gcd n * (m.lcm n).totient`. The side condition `m ≠ 0 ∨ n ≠ 0` records that
`φ` is only taken on positive integers. -/
theorem totient_mul_lcm (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (m * n).totient = m.gcd n * (m.lcm n).totient := sorry

/-- For nonzero coprime natural numbers `m` and `n` the totient–gcd–lcm identity specializes to
`(m * n).totient = (m.lcm n).totient`. -/
theorem totient_mul_lcm_gcd_eq_one (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (h : m.gcd n = 1) :
    (m * n).totient = (m.lcm n).totient := sorry

/-- For coprime natural numbers `m` and `n`, the totient–gcd–lcm identity recovers the
multiplicativity of Euler's totient, `(m * n).totient = m.totient * n.totient`. -/
theorem totient_mul_lcm_coprime (m n : ℕ) (h : m.Coprime n) :
    (m * n).totient = m.totient * n.totient := sorry

/-- For a positive natural number `n` the totient–gcd–lcm identity in the equal-argument case
reads `(n * n).totient = n * n.totient`. -/
theorem totient_mul_lcm_self (n : ℕ) (hn : 0 < n) :
    (n * n).totient = n * n.totient := sorry

end Nat
