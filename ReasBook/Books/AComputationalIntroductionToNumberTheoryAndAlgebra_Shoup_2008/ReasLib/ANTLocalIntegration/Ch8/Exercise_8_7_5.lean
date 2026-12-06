/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_5_Composition
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily

/-!
# Composition of almost universal hash families

For a family `Φ : R → S → T` and a family `Φ' : R' → S' → T'` whose target contains `T` via an
embedding `e : T ↪ S'`, the composed family sends `(r, r')` to `Φ' r' ∘ e ∘ Φ r`. This file
records the source composition, its collision-set count comparison, and the fact that almost
universality is additive under composition. The composition itself lives in
`Ch8.Exercise_8_7_5_Composition`.
-/

public section

universe u v w x y z

namespace HashFamily

variable {R : Type u} {R' : Type v} {S : Type w} {S' : Type x} {T : Type y} {T' : Type z}

/-- Collision count of the composed family: for a fixed pair of inputs, the number of composed
keys `(r, r')` that collide is at most the number of inner colliding keys times the number of
outer keys. -/
theorem comp_collisionFiber_le [Fintype R] [Fintype R'] [DecidableEq T] [DecidableEq T']
    (Φ : R → S → T) (Φ' : R' → S' → T') (e : T ↪ S') (s s' : S) :
    (collisionFiber (comp Φ Φ' e) s s').card ≤
      (collisionFiber Φ s s').card * Fintype.card R' +
        ∑ r ∈ Finset.univ.filter (fun r => Φ r s ≠ Φ r s'),
          (collisionFiber Φ' (e (Φ r s)) (e (Φ r s'))).card :=
  sorry

/-- Exercise 8.7.5. If `{Φ_r}_{r ∈ R} : S → T` is an ε-almost universal family of hash functions
and `{Φ'_{r'}}_{r' ∈ R'}` is an ε'-almost universal family with `T` embedded in `S'`
via `e : T ↪ S'`, then the composed family `{Φ'_{r'} ∘ Φ_r}_{(r, r') ∈ R × R'}` from `S` to `T'`
is `(ε + ε')`-almost universal. -/
theorem comp_isAlmostUniversal [Fintype R] [Fintype R'] [DecidableEq T] [DecidableEq T']
    (Φ : R → S → T) (Φ' : R' → S' → T') (e : T ↪ S') {ε ε' : ℚ}
    (hΦ : IsAlmostUniversal Φ ε) (hΦ' : IsAlmostUniversal Φ' ε') :
    IsAlmostUniversal (comp Φ Φ' e) (ε + ε') :=
  sorry

end HashFamily

end
