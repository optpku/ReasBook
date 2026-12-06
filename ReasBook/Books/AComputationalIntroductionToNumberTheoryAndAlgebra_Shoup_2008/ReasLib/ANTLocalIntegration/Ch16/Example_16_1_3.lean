/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Example 16.1.3

"A computational introduction to number theory and algebra", §16.1 (*Algebras*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 440.



The source defines an embedding of rings to be an injective ring homomorphism. Identifying
`R` with its image subring `τ.range` of `E`, this item is Example 16.1.2 applied to that
image: the canonical instance `Subring.toAlgebra` at `τ.range` makes `E` an `τ.range`-algebra
via inclusion, and its structure map is the inclusion of the image. No new algebra is
constructed at the level of `R`; the bridge records that through the image identification
`c ↦ ⟨τ c, ⟨c, rfl⟩⟩` the structure map recovers `τ`.
-/

@[expose] public section

universe u v

namespace Algebra

variable {R : Type u} {E : Type v} [CommRing R] [CommRing E]

/-- Example 16.1.3: if `τ : R → E` is an embedding of rings, then, viewing `R` as its image
subring `τ.range` of `E`, the inclusion algebra on `τ.range` has structure map sending the
image `⟨τ c, ⟨c, rfl⟩⟩` of `c` to `τ c`. Thus `E` is an `R`-algebra via inclusion. -/
theorem embeddingAlgebraMap_coe (τ : R →+* E) (hτ : Function.Injective τ) (c : R) :
    algebraMap τ.range E ⟨τ c, ⟨c, rfl⟩⟩ = τ c :=
  sorry

/-- The scalar action of the inclusion algebra at the image `τ.range` is multiplication in
`E` by the image of the scalar: `⟨τ c, ⟨c, rfl⟩⟩ • α = τ c * α`, the source's
`c α := τ(c) α` with `τ` the embedding. -/
theorem embeddingAlgebra_smul (τ : R →+* E) (hτ : Function.Injective τ) (c : R) (α : E) :
    (⟨τ c, ⟨c, rfl⟩⟩ : τ.range) • α = τ c * α :=
  sorry

end Algebra
