/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_Coordinates
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Uniform random dual elements and their coordinate vectors (Shoup, Remark 18.3.4)

Under the standing §18.3 setup — `F` a finite field, `V` a finite-dimensional `F`-vector space with
basis `𝒮 = (γ₁, …, γ_ℓ)` — a uniformly chosen `π ∈ 𝒟_F(V) = Hom_F(V, F)` has, relative to `𝒮`, a
coordinate vector `(π(γ₁), …, π(γ_ℓ))` that is itself uniformly distributed over the coordinate
space `F^ℓ`: uniform mass on `𝒟_F(V)` is transported by the linear isomorphism
`S.dualBasis.equivFun : 𝒟_F(V) ≃ₗ[F] (Fin ℓ → F)` to uniform mass on the coordinate column
vectors.

Uniformity is expressed by counting: for a proposed coordinate vector `d`, the number of `π` whose
coordinate vector is `d` equals the number of coordinate vectors equal to `d`, namely `1` (every
entry is fixed). The set `Module.Dual F V` is finite since `F` is finite and `V` is
finite-dimensional; the theorem takes that finiteness as the explicit hypothesis
`[Fintype (Module.Dual F V)]` so that no local instance switching is needed.
-/

public section

open Module

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V]
  [Module F V]

/-- Remark 18.3.4: under the standing §18.3 setup with `F` finite, choosing `π ∈ 𝒟_F(V)`
uniformly at random amounts to choosing at random the entries of the coordinate vector of `π`
relative to a fixed basis `𝒮 = S` of `V`; concretely, for a proposed coordinate vector
`d : Fin ℓ → F`, the number of dual elements `π` whose coordinate vector
`dualCoordVec S π = (π(γ₁), …, π(γ_ℓ))` equals `d` is the same as the number of coordinate
vectors in `Fin ℓ → F` equal to `d`, namely `1`. The finiteness of `𝒟_F(V)` that makes the
uniform counting distribution meaningful is carried as the explicit hypothesis
`[Fintype (Module.Dual F V)]`; under the standing §18.3 assumptions it is supplied by the fixed
basis through `S.dualBasis.equivFun`. -/
theorem uniform_dualCoordVec {ℓ : ℕ} [Fintype (Module.Dual F V)] (S : Basis (Fin ℓ) F V)
    (d : Fin ℓ → F) :
    (Finset.univ.filter fun π : Module.Dual F V ↦ dualCoordVec S π = d).card =
      (Finset.univ.filter fun v : Fin ℓ → F ↦ v = d).card :=
  sorry

/-- Bridge between the project's dual coordinate vector and mathlib's canonical dual-basis
coordinates: the `j`-th entry of `dualCoordVec S π` is the `j`-th entry of the canonical dual-basis
coordinate function `S.dualBasis.equivFun π : Fin ℓ → F` of `π`. -/
theorem dualCoordVec_eq_dualBasis_equivFun {ℓ : ℕ} (S : Basis (Fin ℓ) F V)
    (π : Module.Dual F V) (j : Fin ℓ) :
    dualCoordVec S π j = S.dualBasis.equivFun π j :=
  sorry

end GeneratingPolynomial

end
