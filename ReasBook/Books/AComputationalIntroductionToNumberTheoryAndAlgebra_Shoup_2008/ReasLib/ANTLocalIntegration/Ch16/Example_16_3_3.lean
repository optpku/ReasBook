/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_3_1

/-!
# Example 16.3.3

"A computational introduction to number theory and algebra", §16.3 (*R-algebra homomorphisms*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 442.










-/

@[expose] public section

/- The canonical owners are `AlgHom.comp`, `AlgHom.range`, `Ideal.quotientKerEquivRange`, and
`Ideal.kerLiftAlg`. The declarations below record the four independent claims of the example. -/

section Composition

variable {R E E' E'' : Type*}

/-- Example 16.3.3 (1): the composition of two `R`-algebra homomorphisms is again an
`R`-algebra homomorphism. -/
def AlgHom.comp_of_algebraHom [CommSemiring R] [Semiring E] [Semiring E']
    [Semiring E''] [Algebra R E] [Algebra R E'] [Algebra R E'']
    (g : E' →ₐ[R] E'') (f : E →ₐ[R] E') : E →ₐ[R] E'' :=
  g.comp f

end Composition

section Range

variable {R E E' : Type*}

/-- Example 16.3.3 (2): the image of an `R`-algebra homomorphism is a subalgebra of its
codomain, and an element lies in that image exactly when it is a value of the homomorphism. -/
theorem AlgHom.range_isSubalgebra [CommSemiring R] [Semiring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') :
    ∃ S' : Subalgebra R E', (S' : Set E') = Set.range ρ :=
  ⟨ρ.range, rfl⟩

/-- The members of the image subalgebra of `ρ` are exactly the values of `ρ`. -/
theorem AlgHom.mem_range_subalgebra_iff [CommSemiring R] [Semiring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') (y : E') :
    y ∈ ρ.range ↔ ∃ α, ρ α = y :=
  ρ.mem_range

end Range

section QuotientKernel

variable {R E E' : Type*}

/-- Example 16.3.3 (3): if `K` is the kernel of an `R`-algebra homomorphism `ρ`, then the
quotient algebra `E/K` is isomorphic as an `R`-algebra to the range of `ρ`. -/
noncomputable def Ideal.quotientKerAlgEquivOfIdealKer [CommSemiring R] [Ring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') (K : Ideal E)
    (hK : K = RingHom.ker ρ) [K.IsTwoSided] : (E ⧸ K) ≃ₐ[R] ρ.range :=
  hK.symm ▸ Ideal.quotientKerEquivRange ρ

/-- The named-kernel comparison restricts on representatives to the canonical quotient-kernel
comparison. -/
theorem Ideal.quotientKerAlgEquivOfIdealKer_apply_mk [CommSemiring R] [Ring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') (K : Ideal E) [K.IsTwoSided]
    (hK : K = RingHom.ker ρ) (α : E) :
    Ideal.quotientKerAlgEquivOfIdealKer ρ K hK (Ideal.Quotient.mk K α) =
      Ideal.quotientKerEquivRange ρ (Ideal.Quotient.mk (RingHom.ker ρ) α) :=
  sorry

/-- On representatives, the canonical quotient-kernel isomorphism sends `[α]_K` to the
element of the range represented by `ρ(α)`. -/
@[simp]
theorem Ideal.quotientKerEquivRange_mk [CommSemiring R] [Ring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') (α : E) :
    Ideal.quotientKerEquivRange ρ (Ideal.Quotient.mk (RingHom.ker ρ) α) =
      (⟨ρ α, ρ.mem_range_self α⟩ : ρ.range) :=
  sorry

end QuotientKernel

section QuotientLift

variable {R E E' : Type*}

/-- Example 16.3.3 (4): the map `ρ̄ : E/K → E′`, `[α]_K ↦ ρ(α)`, is the canonical
kernel lift `Ideal.kerLiftAlg ρ`. -/
noncomputable def AlgHom.quotientKerLift [CommSemiring R] [Ring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') :
    (E ⧸ RingHom.ker ρ) →ₐ[R] E' :=
  Ideal.kerLiftAlg ρ

/-- The quotient lift `E/K → E′` sends a quotient class `[α]_K` to `ρ(α)`. -/
@[simp]
theorem AlgHom.quotientKerLift_mk [CommSemiring R] [Ring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') (α : E) :
    ρ.quotientKerLift (Ideal.Quotient.mk (RingHom.ker ρ) α) = ρ α :=
  sorry

/-- The quotient lift `ρ̄ : E/K → E′` is injective. -/
theorem AlgHom.quotientKerLift_injective [CommSemiring R] [Ring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') :
    Function.Injective ρ.quotientKerLift :=
  Ideal.kerLiftAlg_injective ρ

/-- The image of the quotient lift `ρ̄ : E/K → E′` is exactly the range of `ρ`. -/
theorem AlgHom.quotientKerLift_mem_range_iff [CommSemiring R] [Ring E] [Semiring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') (β : E') :
    β ∈ ρ.range ↔
    ∃ α, ρ.quotientKerLift (Ideal.Quotient.mk (RingHom.ker ρ) α) = β :=
  sorry

end QuotientLift
