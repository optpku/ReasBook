/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_6_6_Restriction

/-!
# Exercise 7.6.6: restriction of a ring homomorphism to a subring and its kernel

Shoup, §7.4 "Ring homomorphisms and isomorphisms" (source prose prints this as EXERCISE 7.51):
"Let `ρ : R → R′` be a ring homomorphism. Let `S` be a subring of `R`, and let `τ : S → R′` be the
restriction of `ρ` to `S`. Show that `τ` is a ring homomorphism and that `Ker τ = Ker ρ ∩ S`."

Mathlib already owns the bundled restricted map, `RingHom.domRestrict ρ S : S →+* R′`, whose
underlying function is `ρ` composed with the inclusion `S ↪ R`. Clause (1), that `τ` is a ring
homomorphism, is therefore realized by that shipped owner (with the value rule `τ x = ρ x`), and
clause (2) becomes the source-faithful kernel identity
`ker τ = Ideal.comap (Subring.subtype S) (ker ρ)`, the preimage reading of `Ker ρ ∩ S`, together
with its membership corollary. The reusable kernel API is owned by the sibling module
`Ch7.Exercise_7_6_6_Restriction`. All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- Exercise 7.6.6 (1). The restriction `τ : S →+* R'` of the ring homomorphism `ρ : R →+* R'` to
the subring `S ≤ R` is a ring homomorphism, and it agrees with `ρ` on `S`: for `x ∈ S`,
`ρ.domRestrict S x = ρ x`. The bundled owner `RingHom.domRestrict ρ S` witnesses the ring
homomorphism clause, and this companion records the pointwise restriction law. -/
theorem exercise_7_6_6_restriction_apply {R : Type u} {R' : Type v} [Ring R] [Semiring R']
    (ρ : R →+* R') (S : Subring R) (x : S) :
    ρ.domRestrict S x = ρ x :=
  sorry

/-- Exercise 7.6.6 (2). The kernel of the restriction `τ = ρ.domRestrict S` is `Ker ρ ∩ S`: it is
the preimage of `Ker ρ` along the inclusion `Subring.subtype S : S →+* R`, i.e.
`Ideal.comap (Subring.subtype S) (ker ρ)`. -/
theorem exercise_7_6_6_ker_eq {R : Type u} {R' : Type v} [Ring R] [Semiring R']
    (ρ : R →+* R') (S : Subring R) :
    RingHom.ker (ρ.domRestrict S)
      = Ideal.comap (Subring.subtype S) (RingHom.ker ρ) :=
  sorry

/-- Exercise 7.6.6 (2). Membership form of `Ker τ = Ker ρ ∩ S`: an element `x ∈ S` lies in the
kernel of the restriction `τ = ρ.domRestrict S` if and only if `ρ x = 0`. -/
theorem exercise_7_6_6_ker_mem {R : Type u} {R' : Type v} [Ring R] [Semiring R']
    (ρ : R →+* R') (S : Subring R) (x : S) :
    x ∈ RingHom.ker (ρ.domRestrict S) ↔ ρ x = 0 :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.6.6: the bundled restriction `RingHom.domRestrict`
-- and its value rule, the kernel owners `RingHom.ker` / `RingHom.mem_ker`, and the preimage bridges
-- `Ideal.comap` / `Ideal.mem_comap` / `Subring.subtype`; together with the source-facing clause (1)
-- and clause (2) companions above and the sibling kernel API `Ch7.Exercise_7_6_6_Restriction`.
#check @RingHom.domRestrict
#check @RingHom.restrict_apply
#check @RingHom.ker
#check @RingHom.mem_ker
#check @Ideal.comap
#check @Ideal.mem_comap
#check @Subring.subtype
#check @RingHom.restrictKernel
#check @RingHom.mem_restrictKernel_iff
#check @RingHom.restrictKernel_apply
#check @Ch7.exercise_7_6_6_restriction_apply
#check @Ch7.exercise_7_6_6_ker_eq
#check @Ch7.exercise_7_6_6_ker_mem
