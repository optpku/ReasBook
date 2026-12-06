/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_7
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Remark 8.7.2: universal families are the `1/m`-almost universal families

After introducing the ε-almost universal notion in §8.7, the source records the definitional
identification of the classical notion of a *universal* family with the extremal value `ε = 1/m` of
the ε-almost universal notion. A family `{Φ_r}_{r ∈ R}` of hash functions from `S` to `T` is
universal when the collision probability satisfies `P[Φ_H(s) = Φ_H(s')] ≤ 1/m` for all distinct
inputs, where `H` is uniform over the finite key set `R` and `m := |T|`. The ε-almost universal
owner `HashFamily.IsAlmostUniversal Φ ε` (with the concrete count owner
`HashFamily.collisionFiber`) already records this probability without division, so the remark is
the specialization `ε = 1/|T|`: the source-facing predicate `HashFamily.IsUniversal` and the
labeled bridge `HashFamily.isUniversal_iff_isAlmostUniversal` below.
-/

public section

universe u v w

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}

/-- A hash family `Φ : R → S → T` is *universal* when the collision count at every pair of distinct
inputs is bounded by `1/|T|`: this is the source's `1/m`-almost universal case, `m := |T|`. Since a
uniform key over the finite set `R` collides with probability `#(collisionFiber Φ s s') / |R|`,
this is exactly `P[Φ_H(s) = Φ_H(s')] ≤ 1/|T|` for all `s ≠ s'`. -/
def IsUniversal (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T] : Prop :=
  IsAlmostUniversal Φ (1 / (Fintype.card T : ℚ))

/-- Remark 8.7.2. Thus, `{Φ_r}_{r ∈ R}` is universal if and only if it is `1/m`-almost universal
(here `m := |T|`, rendered as `1 / (Fintype.card T : ℚ)`). -/
theorem isUniversal_iff_isAlmostUniversal (Φ : R → S → T) [Fintype R] [Fintype T]
    [DecidableEq T] :
    IsUniversal Φ ↔ IsAlmostUniversal Φ (1 / (Fintype.card T : ℚ)) :=
  sorry

/-- Specification of `IsUniversal`: it unfolds to the raw collision-count bound
`#(collisionFiber Φ s s') ≤ (1/|T|) * |R|` for all distinct inputs, the division-free form of the
universal condition `P[Φ_H(s) = Φ_H(s')] ≤ 1/|T|`. -/
theorem isUniversal_iff (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T] :
    IsUniversal Φ ↔
      ∀ s s' : S, s ≠ s' →
        ((collisionFiber Φ s s').card : ℚ) ≤ (1 / (Fintype.card T : ℚ)) * (Fintype.card R : ℚ) :=
  sorry

end HashFamily
