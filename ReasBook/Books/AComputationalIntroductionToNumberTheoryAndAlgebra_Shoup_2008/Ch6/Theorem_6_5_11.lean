/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.OrderOfElement.PrimePower

/-!
# Theorem 6.5.11: an element with a minimal prime-power annihilator has that order

Source: Shoup, Theorem 6.37, §6.5 Cyclic groups (carried under this item's label
`Theorem 6.5.11`): if `a` is an element of an abelian group, `p` is a prime, and `e ≥ 1` satisfies
`p ^ e • a = 0` while `p ^ (e - 1) • a ≠ 0`, then `a` has order `p ^ e`.

Translation. The source's `ord(a)` is mathlib's `addOrderOf a`, the scalar `p ^ e • a` is additive
scalar multiplication, and primality is the explicit hypothesis `Nat.Prime p`. The reusable owner
`ReasLib.Algebra.OrderOfElement.PrimePower` carries the statement in the source's exponent `e`,
together with the minimal-annihilator characterization and the `e = 1` boundary case.
-/

public section

universe u

/-
Theorem 6.5.11
-/
#check
  (AddOrderOf.eq_prime_pow_of_prime_nsmul_eq_zero :
    ∀ {G : Type u} [AddCommGroup G] {a : G} {p e : ℕ},
      Nat.Prime p → 1 ≤ e → p ^ e • a = 0 → p ^ (e - 1) • a ≠ 0 → addOrderOf a = p ^ e)

end
