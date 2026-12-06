/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Field.Rat

/-!
# ε-almost universal hash families

Vocabulary for the ε-almost universal notion of hashing. A hash family is a function
`Φ : R → S → T` from a finite key set `R` and an input set `S` to a finite target set `T`; for a
key `r` the hash function is `Φ r`.

A family is *ε-almost universal* when, for every pair of distinct inputs `s ≠ s'`, the probability
that a uniformly random key collides, `P[Φ_H(s) = Φ_H(s')]`, is at most `ε`. With keys uniform over
the finite set `R` this probability is `#(collisionFiber Φ s s') / |R|`, and the condition is
recorded here without division as `#(collisionFiber Φ s s') ≤ ε * |R|`.

The collision fiber `collisionFiber Φ s s'` is the concrete `Finset` of keys realizing the
collision `Φ r s = Φ r s'`; it is the honest data owner of the count, and `IsAlmostUniversal`
is the reusable predicate constraining it.

The main result is the sharp lower bound `1/|T| - 1/|S| ≤ ε` on the collision parameter of any
such family.
-/

public section

universe u v w

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}

/-- The collision fiber of a hash family `Φ : R → S → T` at an input pair `(s, s')`: the set of
keys `r` with `Φ r s = Φ r s'`. This is the concrete data whose cardinality the ε-almost universal
law controls. -/
def collisionFiber (Φ : R → S → T) [Fintype R] [DecidableEq T] (s s' : S) : Finset R :=
  (Finset.univ : Finset R).filter (fun r ↦ Φ r s = Φ r s')

/-- Membership specification for `collisionFiber`: a key `r` is counted exactly when it collides,
that is, `Φ r s = Φ r s'`. -/
theorem mem_collisionFiber {Φ : R → S → T} [Fintype R] [DecidableEq T] {s s' : S} {r : R} :
    r ∈ collisionFiber Φ s s' ↔ Φ r s = Φ r s' :=
  by simp [collisionFiber]

/-- A hash family `Φ : R → S → T` is ε-almost universal when, for all distinct inputs `s ≠ s'`,
the collision count satisfies `#(collisionFiber Φ s s') ≤ ε * |R|`. Written without division, this
is the condition `P[Φ_H(s) = Φ_H(s')] ≤ ε` for a key `H` uniform over the finite key set `R`,
since that probability equals `#(collisionFiber Φ s s') / |R|`. -/
def IsAlmostUniversal (Φ : R → S → T) [Fintype R] [DecidableEq T] (ε : ℚ) : Prop :=
  ∀ s s' : S, s ≠ s' → ((collisionFiber Φ s s').card : ℚ) ≤ ε * (Fintype.card R : ℚ)

/-- Specification of `IsAlmostUniversal`: it unfolds to the raw collision-count bound, the form in
which ε-almost universality is usually stated. -/
theorem isAlmostUniversal_iff (Φ : R → S → T) [Fintype R] [DecidableEq T] (ε : ℚ) :
    IsAlmostUniversal Φ ε ↔
      ∀ s s' : S, s ≠ s' → ((collisionFiber Φ s s').card : ℚ) ≤ ε * (Fintype.card R : ℚ) :=
  by rfl

/-- Monotonicity of `IsAlmostUniversal` in the parameter `ε`: a bound `ε` can always be relaxed to
a larger bound `ε'`. -/
theorem IsAlmostUniversal.mono {Φ : R → S → T} [Fintype R] [DecidableEq T] {ε ε' : ℚ}
    (h : IsAlmostUniversal Φ ε) (hε : ε ≤ ε') : IsAlmostUniversal Φ ε' :=
  by
  intro s s' hne
  exact (h s s' hne).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

/-- Collision-parameter lower bound for ε-almost universal hash families: for any family
`Φ : R → S → T`, the parameter of the ε-almost universal law satisfies
`1/|T| - 1/|S| ≤ ε`. Equivalently, `P[Φ_H(s) = Φ_H(s')] ≥ 1/|T| - 1/|S|` for distinct inputs
`s ≠ s'` in the finite sets `S` and `T`, so no smaller collision bound is possible.

The inequality is obtained by double counting the pairs `(r, s)` with `s` non-diagonal: the total
number of collisions is `∑_{r} #{(s, s') : s ≠ s', Φ r s = Φ r s'}`, which is at least
`|R| · |S| · (|S| - 1) · (1/|T| - 1/|S|)` and at most `ε · |R| · |S| · (|S| - 1)`. -/
theorem one_sub_inv_card_le_of_isAlmostUniversal (Φ : R → S → T)
    [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] [DecidableEq T] {ε : ℚ}
    (hε : 0 ≤ ε) (h : IsAlmostUniversal Φ ε) :
    (1 : ℚ) / (Fintype.card T : ℚ) - (1 : ℚ) / (Fintype.card S : ℚ) ≤ ε :=
  sorry

end HashFamily
