/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

/-!
# Remark 8.7.3

The remark states no new mathematical assertion of its own. After the definitions of ε-almost
universal and ε-almost strongly universal hash families, the text says that constructions,
properties, and applications of these types of hash functions are developed in the exercises
below. It only points forward to later material.

The one notion already owned by the project is `HashFamily.IsAlmostUniversal`: a family
`Φ : R → S → T` with `Fintype R` and `DecidableEq T` and parameter `ε : ℚ` such that for all
distinct inputs `s ≠ s'` the collision fiber satisfies
`(collisionFiber Φ s s').card ≤ ε * Fintype.card R`. This is exactly the ε-almost universal
condition `P[Φ_H(s) = Φ_H(s')] ≤ ε` for a key `H` uniform over `R`. The ε-almost strongly
universal notion named in the surrounding §8.7 prose is defined in the exercises; nothing about
it is asserted or formalized here.
-/

/- Remark 8.7.3. Constructions, properties, and applications of these types of hash functions
are developed in some of the exercises below.

This remark is a forward reference: it introduces no object and asserts no proposition. It follows
the source passages that define both the ε-almost universal and the ε-almost strongly universal
hash families; neither notion is asserted here. Only the ε-almost universal owner is checked. Its
concrete collision count is `HashFamily.collisionFiber`, its specification is
`HashFamily.isAlmostUniversal_iff`, and `HashFamily.IsAlmostUniversal.mono` transports the bound
to a larger `ε`. -/
#check (HashFamily.IsAlmostUniversal : {R S T : Type} → (R → S → T) → [Fintype R] →
  [DecidableEq T] → ℚ → Prop)
#check (HashFamily.collisionFiber : {R S T : Type} → (R → S → T) → [Fintype R] → [DecidableEq T] →
  S → S → Finset R)
#check (HashFamily.isAlmostUniversal_iff : {R S T : Type} → (Φ : R → S → T) → [Fintype R] →
  [DecidableEq T] → (ε : ℚ) → (HashFamily.IsAlmostUniversal Φ ε ↔
    ∀ s s' : S, s ≠ s' → ((HashFamily.collisionFiber Φ s s').card : ℚ) ≤
      ε * (Fintype.card R : ℚ)))
#check (HashFamily.IsAlmostUniversal.mono : {R S T : Type} → [Fintype R] → [DecidableEq T] →
  {Φ : R → S → T} → {ε ε' : ℚ} → HashFamily.IsAlmostUniversal Φ ε → ε ≤ ε' →
    HashFamily.IsAlmostUniversal Φ ε')
