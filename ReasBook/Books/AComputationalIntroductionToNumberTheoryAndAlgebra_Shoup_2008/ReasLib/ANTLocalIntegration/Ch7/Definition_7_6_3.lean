/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Definition 7.6.3: embeddings of a ring in a ring

An injective ring homomorphism `ρ : R →+* E` is called an **embedding** of `R` in `E`. The
defining predicate is `Function.Injective ρ`, canonically characterized by the triviality of the
kernel. In this case the image `Im ρ` is the subring `ρ.range` of `E`, and `R` is isomorphic to it
through the canonical range equivalence `R ≃+* ρ.range` whose underlying map is the range
restriction `ρ.rangeRestrict`.

The source's final remark - that one may identify `a ∈ R` with `ρ a ∈ E` and call `R` a subring
of `E` after renaming elements - is recorded by the value-agreement lemma
`definition_7_6_3_rangeEquiv_apply` and the commuting triangle with the range inclusion
`definition_7_6_3_rangeEquiv_comp_subtype`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

@[expose] public section

universe u v

namespace Ch7

/-- **Definition 7.6.3** (1). An injective ring homomorphism `ρ : R →+* E` is called an embedding
of `R` in `E`; this clause records the canonical characterization of that predicate by a trivial
kernel. -/
theorem definition_7_6_3_isEmbedding_iff {R : Type u} {E : Type v} [Ring R] [Semiring E]
    (ρ : R →+* E) : Function.Injective ρ ↔ RingHom.ker ρ = ⊥ :=
  sorry

/-- **Definition 7.6.3** (2). The image `Im ρ` of a ring homomorphism `ρ : R →+* E` is the subring
`ρ.range` of `E`, whose elements are exactly the values `ρ a`. Injectivity is not needed for this
clause. -/
theorem definition_7_6_3_range {R : Type u} {E : Type v} [Ring R] [NonAssocRing E]
    (ρ : R →+* E) {y : E} : y ∈ ρ.range ↔ ∃ a : R, ρ a = y :=
  sorry

/-- **Definition 7.6.3** (3). For an embedding `ρ : R →+* E`, the rings `R` and `Im ρ` are
isomorphic: there exists a ring equivalence `R ≃+* ρ.range`. -/
theorem definition_7_6_3_equiv {R : Type u} {E : Type v} [Ring R] [NonAssocRing E]
    (ρ : R →+* E) (hρ : Function.Injective ρ) : Nonempty (R ≃+* ρ.range) :=
  sorry

/-- The canonical range equivalence `R ≃+* ρ.range` of an injective ring homomorphism `ρ`, whose
underlying map is the range restriction `ρ.rangeRestrict`. -/
noncomputable def definition_7_6_3_rangeEquiv {R : Type u} {E : Type v} [Ring R]
    [NonAssocRing E] (ρ : R →+* E) (hρ : Function.Injective ρ) : R ≃+* ρ.range :=
  RingEquiv.ofBijective ρ.rangeRestrict
    ⟨fun _ _ h ↦ hρ (Subtype.ext_iff.mp h), ρ.rangeRestrict_surjective⟩

/-- Value agreement of the canonical range equivalence: the range element attached to `a : R` is
`ρ a`. This records the source convention of writing `a` for `ρ a` when an element of `E` is
required. -/
theorem definition_7_6_3_rangeEquiv_apply {R : Type u} {E : Type v} [Ring R] [NonAssocRing E]
    (ρ : R →+* E) (hρ : Function.Injective ρ) (a : R) :
    ((definition_7_6_3_rangeEquiv ρ hρ) a : E) = ρ a :=
  sorry

/-- Canonicality of the range equivalence: postcomposing it with the range inclusion
`Subring.subtype ρ.range` recovers `ρ`. -/
theorem definition_7_6_3_rangeEquiv_comp_subtype {R : Type u} {E : Type v} [Ring R]
    [NonAssocRing E] (ρ : R →+* E) (hρ : Function.Injective ρ) :
    (Subring.subtype ρ.range).comp (definition_7_6_3_rangeEquiv ρ hρ) = ρ :=
  sorry

/-- The range restriction `ρ.rangeRestrict : R →+* ρ.range` is bijective for an injective `ρ`; it
is the underlying map of the canonical range equivalence. -/
theorem definition_7_6_3_rangeRestrict_bijective {R : Type u} {E : Type v} [Ring R]
    [NonAssocRing E] (ρ : R →+* E) (hρ : Function.Injective ρ) :
    Function.Bijective ρ.rangeRestrict :=
  sorry

end Ch7
