/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_3

/-!
# The Frobenius map on `E` over `F`

Definition 19.2.1 names the map `σ : E → E` of Theorem 19.2.3 as the Frobenius map on `E`
over `F`. This is canonical reuse: the bundled owner is
`Ch19.Theorem_19_2_3.frobeniusMap : E →ₐ[F] E`, with pointwise law `σ α = α ^ q` for
`q = Fintype.card F`.
-/

public section

universe u v

open Ch19.Theorem_19_2_3

/-
Definition 19.2.1: The map `σ` defined in Theorem 19.7 is called the Frobenius map on `E`
over `F`. In Lean this is the bundled `F`-algebra endomorphism
`frobeniusMap F E : E →ₐ[F] E` of Theorem 19.2.3, built from
`FiniteField.frobeniusAlgHom F E` for a finite field `F` and an `F`-algebra `E`.
-/
#check @frobeniusMap

/-
Auxiliary checks: pointwise `α ↦ α ^ Fintype.card F` behavior and its mathlib owner.
These are supporting evidence for the main entry above, not separate entries.
-/
#check @frobeniusMap_apply
#check @coe_frobeniusMap
#check @FiniteField.frobeniusAlgHom_apply

end
