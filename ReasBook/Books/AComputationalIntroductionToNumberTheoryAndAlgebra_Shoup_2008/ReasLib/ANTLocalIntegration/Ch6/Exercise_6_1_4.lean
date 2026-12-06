/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Exercise 6.1.4: a nontrivial element killed by `2` in a finite abelian group of even order

Shoup, Exercise 6.1.4 (§6.1 Definitions, basic properties, and examples): let `G` be a finite
abelian group of even order. Then there exists `a ∈ G` with `a ≠ 0_G` and `2a = 0_G`.

The source is an existence statement, so it is formalized directly as a `Prop`-valued theorem
over the ambient additive abelian group. In additive notation `2a` is the doubled element
`2 • a`, and `0_G` is `0`. The existence of such an `a` is exactly Cauchy's theorem in the
additive case specialized to the prime `2`; the canonical mathlib owners reused here are

* `exists_prime_addOrderOf_dvd_card'`, the finite additive Cauchy theorem giving `∃ x,
  addOrderOf x = 2` from `2 ∣ Nat.card G`;
* `addOrderOf_eq_prime_iff`, which unwinds `addOrderOf x = 2` into `2 • x = 0 ∧ x ≠ 0`;
* `AddSubgroup.even G`, the (additive) subgroup of `2`-torsion/even elements, whose membership is
  spelled out by `AddSubgroup.mem_even`.

The labeled source-facing entry is the main theorem below; a companion theorem records the same
existence through the canonical `AddSubgroup.even` view, and the trailing `#check` block binds the
reused mathlib surface.
-/

@[expose] public section

universe u

namespace Ch6

/-- Exercise 6.1.4: if `G` is a finite abelian group of even order, then there is `a ∈ G` with
`a ≠ 0_G` and `2a = 0_G`. Here `2a` is the additive double `2 • a` and `0_G` is `0`, so the
statement says `G` contains a nontrivial element killed by multiplication by `2`. -/
theorem exists_ne_zero_two_nsmul_eq_zero_of_even_card {G : Type u} [AddCommGroup G] [Finite G]
    (hcard : Even (Nat.card G)) : ∃ a : G, a ≠ 0 ∧ 2 • a = 0 :=
  sorry

/-- The actual two-torsion subgroup is the kernel of doubling. -/
theorem exists_ne_zero_mem_two_torsion_of_even_card {G : Type u}
    [AddCommGroup G] [Finite G] (hcard : Even (Nat.card G)) :
    ∃ a ∈ (zsmulAddGroupHom (2 : ℤ) : G →+ G).ker, a ≠ 0 := by sorry

end Ch6

-- Canonical mathlib owners reused by Exercise 6.1.4, and the shipped source-facing entries:
#check @exists_prime_addOrderOf_dvd_card'
#check @addOrderOf_eq_prime_iff
#check @Ch6.exists_ne_zero_two_nsmul_eq_zero_of_even_card
#check @Ch6.exists_ne_zero_mem_two_torsion_of_even_card

end
