/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index

/-!
# Exercise 6.4.7: `(H + K)/K ≅ H/(H ∩ K)` and `|H + K| = |H||K|/|H ∩ K|`

Shoup, Exercise 6.28 (labelled Exercise 6.4.7 here): let `G` be an abelian group with subgroups
`H` and `K`. Then

(a) `(H + K)/K ≅ H/(H ∩ K)`, and
(b) if `H` and `K` are finite then `|H + K| = |H||K|/|H ∩ K|`.

Translation: in an abelian group the subgroup sum `H + K` is the lattice supremum `H ⊔ K` of
`AddSubgroup G` and the intersection `H ∩ K` is the lattice infimum `H ⊓ K`. The source
quotients are the bundled quotient types with the "subgroup viewed inside a subgroup" owner
`K.addSubgroupOf (H ⊔ K)` (for `(H + K)/K`) and `K.addSubgroupOf H` (for `H/(H ∩ K)`); additive
normality of `K` inside `H ⊔ K` and inside `H` is discharged automatically from the abelian
hypothesis, so no explicit normality arguments are needed.

Part (a) is the `.symm` of Mathlib's additive second isomorphism theorem
`QuotientAddGroup.quotientInfEquivSumNormalQuotient`, whose source direction is
`H/(H ∩ K) → (H + K)/K`; the exported bridge `Ch6.supQuotientEquivInfQuotient` states the exact
source direction `(H + K)/K ≃+ H/(H ∩ K)`.
The cardinality identity of (b) has no packaged
owner and is stated source-faithfully: `exercise_6_4_7_card` is the literal division form under the
source's finiteness hypothesis, and `exercise_6_4_7_card_mul` is the division-free companion.
Finiteness of a subgroup is expressed directly as `Set.Finite (H : Set G)`, since `Nat.card H ≠ 0`
does not encode finiteness.
-/

public section

universe u

namespace Ch6

variable {G : Type u} [AddCommGroup G]

/-- The additive second isomorphism theorem in the source direction
`(H + K)/K ≅ H/(H ∩ K)`; the quotient `(H + K)/K` is
`(H ⊔ K) ⧸ K.addSubgroupOf (H ⊔ K)`, while the quotient `H/(H ∩ K)` is
`H ⧸ K.addSubgroupOf H`. -/
noncomputable def supQuotientEquivInfQuotient (H K : AddSubgroup G) :
    (H ⊔ K : AddSubgroup G) ⧸ K.addSubgroupOf (H ⊔ K) ≃+ H ⧸ K.addSubgroupOf H :=
  (QuotientAddGroup.quotientInfEquivSumNormalQuotient H K).symm

/-- The source-direction bridge is the inverse of Mathlib's additive second
isomorphism theorem `QuotientAddGroup.quotientInfEquivSumNormalQuotient`. -/
theorem supQuotientEquivInfQuotient_symm (H K : AddSubgroup G) :
    (supQuotientEquivInfQuotient H K).symm =
      QuotientAddGroup.quotientInfEquivSumNormalQuotient H K :=
  sorry

/-- Exercise 6.4.7 (1): for an abelian group `G` with subgroups `H` and `K`, the quotient
`(H + K)/K`, realized as `(H ⊔ K) ⧸ K.addSubgroupOf (H ⊔ K)`, is isomorphic to the quotient
`H/(H ∩ K)`, realized as `H ⧸ K.addSubgroupOf H`. This is the source direction of the additive
Noether second isomorphism theorem, exposed as `Ch6.supQuotientEquivInfQuotient H K`. -/
noncomputable def exercise_6_4_7 (H K : AddSubgroup G) :
    (H ⊔ K : AddSubgroup G) ⧸ K.addSubgroupOf (H ⊔ K) ≃+ H ⧸ K.addSubgroupOf H :=
  supQuotientEquivInfQuotient H K

/-- Exercise 6.4.7 (2): for an abelian group `G` and finite subgroups `H` and `K`, the
cardinality identity `|H + K| = |H||K|/|H ∩ K|`, i.e.
`Nat.card (H ⊔ K) = Nat.card H * Nat.card K / Nat.card (H ⊓ K)`. -/
theorem exercise_6_4_7_card (H K : AddSubgroup G)
    (hH : (H : Set G).Finite) (hK : (K : Set G).Finite) :
    Nat.card (H ⊔ K : AddSubgroup G) =
      Nat.card H * Nat.card K / Nat.card (H ⊓ K : AddSubgroup G) :=
  sorry

/-- Division-free cardinality form: under the finiteness hypotheses of part (b), the
cardinality identity equivalently reads `|H + K| * |H ∩ K| = |H| * |K|`, stated as
`Nat.card (H ⊔ K) * Nat.card (H ⊓ K) = Nat.card H * Nat.card K`. -/
theorem exercise_6_4_7_card_mul (H K : AddSubgroup G)
    (hH : (H : Set G).Finite) (hK : (K : Set G).Finite) :
    Nat.card (H ⊔ K : AddSubgroup G) * Nat.card (H ⊓ K : AddSubgroup G) =
      Nat.card H * Nat.card K :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.4.7: the "subgroup viewed in a subgroup" owner and
-- the index/cardinality bridge, together with the source-facing entries shipped by this file.
#check @Ch6.supQuotientEquivInfQuotient
#check @Ch6.supQuotientEquivInfQuotient_symm
#check @AddSubgroup.addSubgroupOf
#check @AddSubgroup.card_mul_index
#check @AddSubgroup.index_eq_card
#check @Nat.card_congr
#check @Ch6.exercise_6_4_7
#check @Ch6.exercise_6_4_7_card
#check @Ch6.exercise_6_4_7_card_mul
