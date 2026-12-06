/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_3_2_Cosets

open scoped Pointwise

/-!
# Definition 6.3.3: representatives of a coset

Shoup, section 6.3: "Any member of a coset is called a representative of the coset." Given a group
`G` and a subgroup `H`, the coset of `a` is `[a]_H = aH = {a * h : h ∈ H}`, i.e. the scalar set
action `a • (H : Set G)` (multiplicative form) or `a +ᵥ (H : Set G)` (additive form). This item
fixes only the vocabulary: an element `b` is a representative of the coset `aH` exactly when
`b ∈ a • (H : Set G)`, the membership statement already owned by mathlib's coset API and bridged
here as the named predicates `Ch6.isRepresentative` and `Ch6.isAddRepresentative`.

The genuinely new payload of this item, beyond the membership terminology, is the existence of a
*chosen* representative: the chosen-representative map `cosetOut` selects a canonical element of
every coset, exposed downstream through `Ch6.cosetOut_mem` and `Ch6.cosetOut_class_eq`.
-/

public section

universe u

namespace Ch6

/-- Definition 6.3.3: any member of the coset `[a]_H = aH = a • (H : Set G)` is called a
representative of that coset. This predicate `isRepresentative H a b` records that `b` is a member
of the coset of `a`, i.e. `b ∈ a • (H : Set G)`; it is the source's multiplicative reading, with
the additive reading provided by `isAddRepresentative`. -/
def isRepresentative {G : Type u} [Group G] (H : Subgroup G) (a b : G) : Prop :=
  b ∈ a • (H : Set G)

/-- Additive form of Definition 6.3.3: any member of the coset `[a]_H = a + H = a +ᵥ (H : Set G)`
is called a representative of that coset. This predicate records that `b` lies in the coset of `a`,
matching the source's additive presentation `[a]_H = a + H := {a + h : h ∈ H}`. -/
def isAddRepresentative {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) : Prop :=
  b ∈ a +ᵥ (H : Set G)

/-- Defining property of `isRepresentative`: `b` is a representative of the coset `aH` exactly when
`b ≡ a (mod H)` in the sense of Notation 6.3.2, i.e. `a⁻¹ * b ∈ H`. -/
theorem isRepresentative_iff {G : Type u} [Group G] (H : Subgroup G) (a b : G) :
    isRepresentative H a b ↔ a⁻¹ * b ∈ H :=
  sorry

/- Representatives of the coset `aH` are exactly the elements of the coset class `[a]_H`: `b` is a
representative of `aH` if and only if `(b : G ⧸ H) = a`. -/
theorem isRepresentative_class_eq {G : Type u} [Group G] (H : Subgroup G) (a b : G) :
    isRepresentative H a b ↔ (b : G ⧸ H) = a :=
  sorry

/-- Additive companion of the defining property: `b` is a representative of the coset `a + H`
exactly when `b ≡ a (mod H)` in the additive sense of Notation 6.3.2, i.e. `b - a ∈ H`. -/
theorem isAddRepresentative_iff {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    isAddRepresentative H a b ↔ b - a ∈ H :=
  sorry

/-- Standard example: `a` is itself a member of the coset `aH`, hence a representative of its own
coset. This is the source's `x ∈ [a]_H ⇐⇒ x ≡ a (mod H)` specialization at `x = a`. -/
theorem isRepresentative_self {G : Type u} [Group G] (H : Subgroup G) (a : G) :
    isRepresentative H a a :=
  sorry

/-- The chosen representative `cosetOut H q` of the coset `q` is a `Quotient.out` of the coset
setoid `QuotientGroup.leftRel H`, hence a canonical element of `q`. -/
noncomputable def cosetOut {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) : G :=
  -- Local instance justification (noncanonical choice): `q.out` needs the coset setoid
  -- `QuotientGroup.leftRel H` pinned down explicitly, since it is not inferable from `q` alone.
  letI := (QuotientGroup.leftRel H : Setoid G)
  Quotient.out q

/-- Chosen representatives: the canonical chosen element `cosetOut H q` of the coset `q` (the
`Quotient.out` of the coset setoid `QuotientGroup.leftRel H`) lies in `q`, so it is a representative
of that coset. -/
theorem cosetOut_mem {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    isRepresentative H (cosetOut H q) (cosetOut H q) :=
  sorry

/-- Normal-form/specification lemma for the chosen representative: the coset class of the chosen
representative `cosetOut H q` is `q` itself. -/
theorem cosetOut_class_eq {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    ((cosetOut H q : G) : G ⧸ H) = q :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Definition 6.3.3: the class/coset identification, scalar set
-- action membership, and the canonical chosen representative `Quotient.out`.
#check @QuotientGroup.eq_class_eq_leftCoset
#check @Set.mem_smul_set
#check @Quotient.out
#check @Quotient.out_eq
#check @QuotientAddGroup.out_eq'
