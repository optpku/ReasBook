/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Theorem 7.6.6: the first isomorphism theorem for rings

Shoup, Theorem 7.26, §7.4: for a ring homomorphism `ρ : R →+* R′` with kernel `K` and image
`S′`, there is a ring isomorphism `R ⧸ K ≃+* S′`, given by the map
`ρ̄ : R ⧸ K →+* R′` sending the coset `[a]_K` to `ρ a`, which is injective and has
image `S′`.

Translation. `K` is `RingHom.ker ρ`, `S′` is the subring `ρ.range`, and the isomorphism
`R ⧸ K ≃+* S′` is mathlib's `RingHom.quotientKerEquivRange ρ`. The injective map `ρ̄` is
`RingHom.kerLift ρ`, with coset value `RingHom.kerLift_mk` and injectivity
`RingHom.kerLift_injective`; its image is `ρ.range` by construction of the bundled equivalence.
The source-facing entry below pins the coset action `[a]_K ↦ ρ a` via `RingHom.rangeRestrict`.
-/

public section

universe u v

namespace Ch7

variable {R : Type u} {R' : Type v} [Ring R] [Ring R']

/-- Theorem 7.6.6 (first isomorphism theorem for rings, Theorem 7.26): for `ρ : R →+* R′` the
canonical ring isomorphism `RingHom.quotientKerEquivRange ρ : R ⧸ RingHom.ker ρ ≃+* ρ.range`
sends the coset `[a]_K` of `a : R` modulo `K = RingHom.ker ρ` to `ρ.rangeRestrict a`, i.e. to
`ρ a` viewed in the image `S′ = ρ.range`. -/
theorem theorem_7_6_6_quotientKerEquivRange_apply
    (ρ : R →+* R') (a : R) :
    (RingHom.quotientKerEquivRange ρ) (Ideal.Quotient.mk (RingHom.ker ρ) a)
      = ρ.rangeRestrict a := sorry

end Ch7

end

/-!
Theorem 7.6.6 (Theorem 7.26), canonical API:

* `RingHom.quotientKerEquivRange ρ : R ⧸ RingHom.ker ρ ≃+* ρ.range` — the ring isomorphism
  `R/K ≅ S′`;
* `RingHom.kerLift ρ : R ⧸ RingHom.ker ρ →+* R′` — the ring homomorphism `ρ̄`;
* `RingHom.kerLift_mk` (applied to `ρ` and `a : R`) — the coset value `ρ̄ [a]_K = ρ a`;
* `RingHom.kerLift_injective` — injectivity of `ρ̄`;
* `RingHom.rangeRestrict_surjective` — its image is exactly `S′ = ρ.range`.
-/
#check RingHom.quotientKerEquivRange
#check RingHom.kerLift
#check RingHom.kerLift_mk
#check RingHom.kerLift_injective
#check RingHom.rangeRestrict_surjective
