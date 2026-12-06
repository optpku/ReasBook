/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_6_7_QuotientRange
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_6_1

/-!
# Theorem 7.6.7: the induced map from a quotient by an ideal contained in a kernel

Shoup, Theorem 7.27 (§7.4 Ring homomorphisms and isomorphisms). Let `ρ : R →+* R′` be a ring
homomorphism and `I` an ideal of `R` with `I ⊆ Ker ρ`. There is an induced ring homomorphism
`ρ̄ : R ⧸ I →+* R′` sending the coset `[a]_I` to `ρ a`; moreover `Im ρ̄ = Im ρ`, and `ρ̄` is
injective if and only if `I = Ker ρ`.

The source's `[a]_I ↦ ρ(a)` is the canonical quotient lift `Ideal.Quotient.lift I ρ h`, whose range
is the bundled subring `ρ.range`; the reusable map into the range is `RingHom.toRange ρ I h` from
`Ch7/Theorem_7_6_7_QuotientRange.lean`. The independent clauses are stated as atomic entries (1)–(3).
The source's containment `I ⊆ Ker ρ` is exposed as the equivalent explicit vanishing hypothesis
`h : ∀ a, a ∈ I → ρ a = 0`, which is exactly what `Ideal.Quotient.lift` and `RingHom.toRange` take.
All bodies are `:= sorry`.
-/

public section

universe u v

namespace Ch7

variable {R : Type u} {R' : Type v} [Ring R] [Ring R']

/-- **Theorem 7.6.7 (1)**. For every ideal `I` of `R` with `I ⊆ Ker ρ`, the ring homomorphism
`ρ̄ : R ⧸ I →+* R′` sending `[a]_I` to `ρ a` is defined: `Ideal.Quotient.lift I ρ h` takes the
coset of `a` to `ρ a`. -/
theorem theorem_7_6_7_lift_value (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) (a : R) :
    (Ideal.Quotient.lift I ρ h) (Ideal.Quotient.mk I a) = ρ a :=
  sorry

/-- **Theorem 7.6.7 (2)**. The induced map `ρ̄ = Ideal.Quotient.lift I ρ h : R ⧸ I →+* R′` has
image exactly `Im ρ = ρ.range`. -/
theorem theorem_7_6_7_range (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) :
    (Ideal.Quotient.lift I ρ h).range = ρ.range :=
  sorry

/-- **Theorem 7.6.7 (3)**. The induced map `ρ̄ = Ideal.Quotient.lift I ρ h : R ⧸ I →+* R′` is
injective if and only if `I = Ker ρ`. -/
theorem theorem_7_6_7_injective_iff (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) :
    Function.Injective (Ideal.Quotient.lift I ρ h) ↔ I = RingHom.kerIdeal ρ :=
  sorry

end Ch7

end

-- Theorem 7.6.7: canonical owners, the reusable range-valued map, and the source-facing entries.
#check @RingHom.toRange
#check @RingHom.toRange_mk
#check @RingHom.toRange_injective_iff
#check @RingHom.toRange_comp_mk
#check @RingHom.toRange_comp_quotientKerEquivRange
#check @Ideal.Quotient.lift
#check @Ideal.Quotient.lift_mk
#check @Ideal.injective_lift_iff
#check @Ideal.Quotient.mk_surjective
#check @Ch7.theorem_7_6_7_lift_value
#check @Ch7.theorem_7_6_7_range
#check @Ch7.theorem_7_6_7_injective_iff
