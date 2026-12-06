/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Theorem 19.2.4: the Frobenius map is an automorphism and its fixed points

Let `E` be a finite extension of a finite field `F`, with `q = Fintype.card F`. The
`q`-power Frobenius map `σ : E → E`, `σ α = α ^ q`, is an `F`-algebra automorphism of `E`,
and an element `α : E` is fixed by `σ` if and only if `α` lies in (the image of) `F`.

The automorphism datum is Mathlib's canonical `FiniteField.frobeniusAlgEquivOfAlgebraic F E`;
the fixed-point clause is a bridge to `IsGalois.mem_range_algebraMap_iff_fixed`.
-/

public section

universe u v

namespace Ch19.Theorem_19_2_4

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]

/-- Theorem 19.2.4 (1) (source Theorem 19.8): let `E` be a finite extension of a finite field
`F`, and let `σ` be the Frobenius map on `E` over `F`, given by `σ α = α ^ #F`. Then `σ` is an
`F`-algebra automorphism of `E`. The explicit automorphism datum is Mathlib's bundled
`FiniteField.frobeniusAlgEquivOfAlgebraic F E : Gal(E/F)`, and its underlying function is
bijective. -/
theorem frobenius_isAlgEquiv :
    Function.Bijective ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) ∧
      ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) = fun α : E ↦ α ^ Fintype.card F :=
  ⟨(FiniteField.frobeniusAlgEquivOfAlgebraic F E).bijective, FiniteField.coe_frobeniusAlgEquivOfAlgebraic F E⟩

/-- Theorem 19.2.4 (2) (source Theorem 19.8): for all `α ∈ E`, the Frobenius map satisfies
`σ α = α` if and only if `α ∈ F`, i.e. `α` lies in the image of `algebraMap F E`. -/
theorem frobenius_fixed_iff_mem_range (α : E) :
    FiniteField.frobeniusAlgEquivOfAlgebraic F E α = α ↔ α ∈ Set.range (algebraMap F E) :=
  by
    have hb := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E
    letI : IsGalois F E := IsGalois.of_card_aut_eq_finrank F E (by
      simpa using (Nat.card_congr (Equiv.ofBijective _ hb)).symm)
    constructor
    · intro h
      apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (E := E) α).2
      intro f
      obtain ⟨n, rfl⟩ := hb.2 f
      exact (congrFun (AlgEquiv.coe_pow _ n.1) α).trans (Function.iterate_fixed h _)
    · rintro ⟨β, rfl⟩
      exact (FiniteField.frobeniusAlgEquivOfAlgebraic F E).commutes β

end Ch19.Theorem_19_2_4
