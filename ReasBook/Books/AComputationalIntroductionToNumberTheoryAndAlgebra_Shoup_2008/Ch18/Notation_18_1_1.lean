/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing

/-!
# Notation 18.1.1 (Shoup, §18.1): the pairing `g ⋆ Ψ`

Let `g ∈ F[X]` be a polynomial of degree `k`, written `g = ∑_{j=0}^{k} aⱼ Xʲ`, and let
`Ψ = {αᵢ}` be a sequence in an `F`-vector space `V`. Shoup defines
`g ⋆ Ψ := ∑_{j=0}^{k} aⱼ αⱼ`.

The reusable data owner is `GeneratingPolynomial.star` (with coefficient-level owner
`GeneratingPolynomial.starCore`) in the sibling `Ch18/Notation_18_1_1_Pairing.lean`, together
with the scoped notation `g ⋆ Ψ`. This file records the labeled source entry as the finite-sum
bridge `star_eq_sum_range`, which recovers the source presentation with `k = g.natDegree` and
`aⱼ = g.coeff j`.
-/

public section

open Polynomial
open scoped GeneratingPolynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Notation 18.1.1** (Shoup, §18.1). For `g ∈ F[X]` of degree `k` written
`g = ∑_{j=0}^{k} aⱼ Xʲ` and a sequence `Ψ = {αᵢ}` in an `F`-vector space `V`, the pairing is
`g ⋆ Ψ = ∑_{j=0}^{k} aⱼ • αⱼ`. Concretely, `g ⋆ Ψ = ∑ j ∈ Finset.range (g.natDegree + 1),
g.coeff j • Ψ j`, which is `star g Ψ` from the sibling pairing module. -/
theorem star_eq_sum_range (g : F[X]) (Ψ : ℕ → V) :
    star g Ψ = ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j • Ψ j :=
  sorry

/-- The finite-sum source presentation agrees with the coefficient-indexed pairing: the scoped
notation `g ⋆ Ψ` is `star g Ψ`. -/
example (g : F[X]) (Ψ : ℕ → V) :
    g ⋆ Ψ = ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j • Ψ j :=
  star_eq_sum_range g Ψ

end GeneratingPolynomial

end
