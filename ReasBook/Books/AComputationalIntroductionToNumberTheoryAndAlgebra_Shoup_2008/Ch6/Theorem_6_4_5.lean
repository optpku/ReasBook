/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Theorem 6.4.5: first isomorphism theorem for groups

Shoup, Theorem 6.23 (labelled Theorem 6.4.5 here), §6.4 *Group homomorphisms and
isomorphisms*. Let `ρ : G →* G′` be a group homomorphism with kernel `K = ρ.ker` and image
`H′ = ρ.range`. Then `G/K ≃* H′`; concretely the map `[a]_K ↦ ρ a` is an injective group
homomorphism whose image is `H′`.

The Lean formalization reuses mathlib's canonical owner `QuotientGroup.quotientKerEquivRange`,
the induced homomorphisms `QuotientGroup.kerLift` and `QuotientGroup.rangeKerLift`, and
their value, injectivity and surjectivity facts. The source's `K` and `H′` are the
canonical definitions `ρ.ker` and `ρ.range`. The independent clauses are stated as
atomic typed `#check` entries (1)–(4), one per clause; no local declarations are
introduced.
-/

universe u v

namespace Ch6

variable {G : Type u} {G' : Type v} [Group G] [Group G'] (ρ : G →* G')

/- Theorem 6.4.5 (Shoup Theorem 6.23, first isomorphism theorem). Let `ρ : G →* G′` be a
group homomorphism with kernel `K = ρ.ker` and image `H′ = ρ.range`. Clause (1): there is a
group isomorphism `G ⧸ K ≃* H′`. Clause (2): the induced map `ρ̄ = QuotientGroup.kerLift ρ`
sends the coset `[a]_K` to `ρ a`. Clause (3): `ρ̄` is injective. Clause (4): `ρ̄` maps onto
`H′ = ρ.range`. -/
#check (QuotientGroup.quotientKerEquivRange (φ := ρ) : G ⧸ ρ.ker ≃* ρ.range)

#check (QuotientGroup.kerLift_mk (φ := ρ) : ∀ a : G,
  (QuotientGroup.kerLift ρ) (QuotientGroup.mk a) = ρ a)

#check (QuotientGroup.rangeKerLift_injective ρ : Function.Injective (QuotientGroup.rangeKerLift ρ))

#check (QuotientGroup.rangeKerLift_surjective ρ :
  Function.Surjective (QuotientGroup.rangeKerLift ρ))

end Ch6
