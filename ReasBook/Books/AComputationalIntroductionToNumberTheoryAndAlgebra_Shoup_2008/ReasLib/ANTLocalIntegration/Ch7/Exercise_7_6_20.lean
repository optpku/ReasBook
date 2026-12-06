/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-!
# Exercise 7.6.20: the Chinese remainder theorem for finitely many comaximal ideals

For a commutative ring `R`, ideals `I₁, …, I_k` that are pairwise comaximal, i.e. `I i + I j = ⊤`
for `i ≠ j`, the ring `R ⧸ (I₁ ⋯ I_k)` is isomorphic to the product
`R ⧸ I₁ × ⋯ × R ⧸ I_k`, via the reduction map `a ↦ ([a]_{I i})_i`.

`exercise_7_6_20` is the bundled ring equivalence. `exercise_7_6_20_apply` identifies it with
the reduction map of the source, and `exercise_7_6_20_canonical` records that it is the canonical
Mathlib construction `Ideal.quotientInfRingEquivPiQuotient`, transported along the product =
infimum identity `Ideal.prod_eq_iInf_of_pairwise_isCoprime`.
-/

namespace Ch7

open Ideal Ideal.Quotient Function

universe u

/-- Pairwise comaximality `I i + I j = ⊤` for `i ≠ j` implies pairwise coprimality of ideals. -/
theorem exercise_7_6_20_pairwise_isCoprime {k : ℕ} {R : Type u} [CommRing R]
    (I : Fin k → Ideal R) (hcomax : ∀ i j : Fin k, i ≠ j → I i + I j = ⊤) :
    Pairwise (IsCoprime on I) :=
  sorry

/-- The product of a pairwise comaximal family of ideals indexed by `Fin k` equals its infimum. -/
theorem exercise_7_6_20_prod_eq_iInf {k : ℕ} {R : Type u} [CommRing R]
    (I : Fin k → Ideal R) (hcomax : ∀ i j : Fin k, i ≠ j → I i + I j = ⊤) :
    ∏ i, I i = ⨅ i, I i :=
  sorry

/-- **Exercise 7.6.20**. For a commutative ring `R` and ideals `I` indexed by `Fin k` with
`I i + I j = ⊤` whenever `i ≠ j`, the ring `R ⧸ ∏ i, I i` is isomorphic to the product
`(i : Fin k) → R ⧸ I i`; the isomorphism is the canonical reduction map sending `a` to the
family `([a] mod I i)`. -/
noncomputable def exercise_7_6_20 {k : ℕ} {R : Type u} [CommRing R] (I : Fin k → Ideal R)
    (hcomax : ∀ i j : Fin k, i ≠ j → I i + I j = ⊤) :
    R ⧸ ∏ i, I i ≃+* ((i : Fin k) → R ⧸ I i) :=
  (Ideal.quotEquivOfEq
      (exercise_7_6_20_prod_eq_iInf I hcomax)).trans
    (Ideal.quotientInfRingEquivPiQuotient I (exercise_7_6_20_pairwise_isCoprime I hcomax))

/-- The isomorphism of Exercise 7.6.20 sends the class of `a` modulo `∏ i, I i` to the family of
residue classes `([a] mod I i)`. -/
theorem exercise_7_6_20_apply {k : ℕ} {R : Type u} [CommRing R] (I : Fin k → Ideal R)
    (hcomax : ∀ i j : Fin k, i ≠ j → I i + I j = ⊤) (a : R) :
    exercise_7_6_20 I hcomax (Ideal.Quotient.mk (∏ i, I i) a) =
      fun i : Fin k ↦ Ideal.Quotient.mk (I i) a :=
  sorry

/-- The isomorphism of Exercise 7.6.20 is the canonical Chinese remainder equivalence
`Ideal.quotientInfRingEquivPiQuotient` transported along the identity
`∏ i, I i = ⨅ i, I i`. -/
theorem exercise_7_6_20_canonical {k : ℕ} {R : Type u} [CommRing R] (I : Fin k → Ideal R)
    (hcomax : ∀ i j : Fin k, i ≠ j → I i + I j = ⊤) :
    exercise_7_6_20 I hcomax =
      (Ideal.quotEquivOfEq
          (exercise_7_6_20_prod_eq_iInf I hcomax)).trans
        (Ideal.quotientInfRingEquivPiQuotient I (exercise_7_6_20_pairwise_isCoprime I hcomax)) :=
  sorry

end Ch7
