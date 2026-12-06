/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subgroup
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Submonoid.Pointwise

/-!
# Exercise 7.1.2: the ring-theoretic product of additive subgroups

Shoup, §7.1.1, Exercise 7.2 (carried under this item's label `Exercise 7.1.2`): let `R` be a
(commutative) ring with unity. For additive subgroups `A` and `B` of `R`, their *ring-theoretic
product* `AB` is the set of all elements of `R` expressible as a finite sum
`a₁ * b₁ + ⋯ + aₖ * bₖ` with `a₁, …, aₖ ∈ A` and `b₁, …, bₖ ∈ B`, the empty sum `0_R` included.
The exercise asks, for all additive subgroups `A`, `B`, `C` of `R`, to show that

(a) `AB` is itself an additive subgroup of `R`;
(b) `AB = BA`;
(c) `A * (BC) = (AB) * C`;
(d) `A * (B + C) = AB + AC`, where `B + C` is the subgroup sum.

The canonical owner is mathlib's scoped `AddSubgroup.mul` (`open scoped Pointwise`), whose carrier
is `AddSubgroup.mul_toAddSubmonoid` `(M * N).toAddSubmonoid = M.toAddSubmonoid * N.toAddSubmonoid`,
itself the smallest additive submonoid containing the elementwise products
(`AddSubmonoid.mul_mem_mul`, `AddSubmonoid.mul_eq_closure_mul_set`), i.e. exactly the finite-sum
carrier of the source. Mathlib's commutativity law is `AddSubmonoid.mul_comm_of_commute`, which
needs an explicit `Commute` hypothesis; this is discharged by `Commute.all` under the source's
standing convention (`§7.1`: a "ring" means a commutative ring with unity), so clause (b) holds.
The four declarations below re-expose that shipped API in the source's own phrasing rather than
introducing a competing product owner.
-/

open scoped Pointwise

public section

universe u

namespace Ch7

/-- Exercise 7.1.2 (1): the ring-theoretic product `AB` of additive subgroups `A` and `B` of a
commutative ring `R` is an additive subgroup of `R`; concretely, it is the bundled subgroup
`M * N`, and every elementwise product `a * b` with `a ∈ M`, `b ∈ N` lies in it. -/
theorem exercise_7_1_2_mul_mem_mul {R : Type u} [CommRing R] (M N : AddSubgroup R) {a b : R}
    (ha : a ∈ M) (hb : b ∈ N) : a * b ∈ (M * N : AddSubgroup R) :=
  sorry

/-- Exercise 7.1.2 (2), carrier form: the underlying additive submonoid of the ring-theoretic
product `M * N` is the smallest additive submonoid containing the elementwise products, i.e. the
finite-sum carrier `{a₁ * b₁ + ⋯ + aₖ * bₖ}` (with the empty sum `0_R`) of the source. -/
theorem exercise_7_1_2_mul_carrier {R : Type u} [CommRing R] (M N : AddSubgroup R) :
    (M * N).toAddSubmonoid = M.toAddSubmonoid * N.toAddSubmonoid :=
  sorry

/-- Exercise 7.1.2 (3): the ring-theoretic product is commutative, `AB = BA`, over a commutative
ring `R`. This is `AddSubmonoid.mul_comm_of_commute` with the commutativity hypothesis discharged
by `Commute.all`. -/
theorem exercise_7_1_2_mul_comm {R : Type u} [CommRing R] (M N : AddSubgroup R) :
    M * N = N * M :=
  sorry

/-- Exercise 7.1.2 (4): the ring-theoretic product is associative, `A * (BC) = (AB) * C`, over a
commutative ring `R`. -/
theorem exercise_7_1_2_mul_assoc {R : Type u} [CommRing R] (M N P : AddSubgroup R) :
    M * (N * P) = (M * N) * P :=
  sorry

/-- Exercise 7.1.2 (5): the ring-theoretic product distributes over the subgroup sum,
`A * (B + C) = AB + AC`, over a commutative ring `R`; the source's `B + C` is the subgroup
join `N ⊔ P`. -/
theorem exercise_7_1_2_mul_sup {R : Type u} [CommRing R] (M N P : AddSubgroup R) :
    M * (N ⊔ P) = M * N ⊔ M * P :=
  sorry

theorem exercise_7_1_2_mem_mul_iff {R : Type u} [CommRing R]
    (M N : AddSubgroup R) (x : R) :
    x ∈ (M * N : AddSubgroup R) ↔
      ∃ (k : ℕ) (a b : Fin k → R),
        (∀ i, a i ∈ M) ∧ (∀ i, b i ∈ N) ∧ x = ∑ i, a i * b i := by
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.1.2, plus the source-facing bridge declarations.
#check @AddSubgroup.mul
#check @AddSubgroup.mul_toAddSubmonoid
#check @AddSubmonoid.mul_mem_mul
#check @AddSubmonoid.mul_eq_closure_mul_set
#check @AddSubmonoid.mul_comm_of_commute
#check @AddSubmonoid.mul_sup
#check @Ch7.exercise_7_1_2_mul_mem_mul
#check @Ch7.exercise_7_1_2_mul_carrier
#check @Ch7.exercise_7_1_2_mul_comm
#check @Ch7.exercise_7_1_2_mul_assoc
#check @Ch7.exercise_7_1_2_mul_sup
