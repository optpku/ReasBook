/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Module.LinearMap.End
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction

/-!
# Remarks on the `F[X]`-module viewpoint (Shoup, Remark 18.6.6)

Shoup notes after Theorem 18.12 that one may place emphasis either on the linear map
`τ ∈ L_F(V)` or purely on the `F[X]`-module structure on `V` with `g·α := g(τ)(α)`. The two
viewpoints are interchangeable:

* forward: an `F`-linear `τ` gives the `F[X]`-module `Module.AEval F V τ` with
  `g • α = (aeval τ g) • α`, and forgetting the module structure recovers
  `τ = Module.AEval.of F V τ.smul' X`;
* backward: an `F[X]`-module structure on `V` (with the `F`-scalar tower) yields the
  `F`-linear map `smulEnd` sending `α` to `X • α`, and `aeval (smulEnd) g` acts on `α` by
  the original `g • α`.

The raw §18.6 operation `g ⊙ α = g(τ)(α)` is `AnnihilatingPolynomial.polynomialSmul`.
-/

@[expose] public section

open Polynomial Module

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
  [Module (Polynomial F) V] [IsScalarTower F (Polynomial F) V]

/-- The endomorphism `τ = X •` attached to an `F[X]`-module structure on `V`: the `F`-linear
map `α ↦ X • α`. This is the `L_F(V)`-component of the "pure `F[X]`-module" viewpoint of
Remark 18.6.6. -/
noncomputable def smulEnd : Module.End F V where
  toFun α := (X : Polynomial F) • α
  map_add' x y := smul_add (X : Polynomial F) x y
  map_smul' c x := by
    rw [show (RingHom.id F) c • ((X : Polynomial F) • x) = c • ((X : Polynomial F) • x) from rfl]
    rw [smul_comm (c : F) (X : Polynomial F) x]

/-- Apply companion of `smulEnd`: `smulEnd` sends `α` to `X • α`. -/
theorem smulEnd_apply (α : V) :
    (smulEnd : Module.End F V) α = (X : Polynomial F) • α :=
  rfl

/-- Backward recovery identity of Remark 18.6.6: for the `F[X]`-module viewpoint, the
polynomial in `smulEnd` acts as the original `F[X]`-scalar multiplication,
`g(smulEnd)(α) = g·α`. -/
theorem aeval_smulEnd_smul (g : Polynomial F) (α : V) :
    (aeval (smulEnd : Module.End F V) g : Module.End F V) α = g • α :=
  sorry

/-- Forward passage of Remark 18.6.6: an `F`-linear `τ` endows `V` with the `F[X]`-module
`Module.AEval F V τ`, whose scalar multiplication is exactly the §18.6 operation
`g ⊙ α = g(τ)(α)`: every element of `Module.AEval F V τ` is of the form `Module.AEval.of F V τ α`
and `g • Module.AEval.of F V τ α = Module.AEval.of F V τ (g ⊙ α)`. -/
theorem remark_18_6_6_viewpoint_equivalence_of (τ : Module.End F V) (g : Polynomial F) (α : V) :
    g • (Module.AEval.of F V τ α) =
      Module.AEval.of F V τ (polynomialSmul τ g α) :=
  sorry

/-- **Remark 18.6.6.** Depending on one's mood, one may place emphasis either on the
`F`-linear map `τ` or purely on the `F[X]`-module viewpoint; the two are interchangeable:

* (1) forward: for `τ : Module.End F V`, mathlib's `F[X]`-module `Module.AEval F V τ` has
  scalar multiplication `g • Module.AEval.of F V τ α = Module.AEval.of F V τ (g ⊙ α)`,
  i.e. `g·α = g(τ)(α)` under the identification of §18.6;
* (2) backward: for an `F[X]`-module structure on `V` (with `IsScalarTower F F[X] V`), the
  endomorphism `smulEnd` sending `α` to `X • α` satisfies
  `aeval smulEnd g α = g • α`, so the `F[X]`-scalar multiplication is `g(smulEnd)(α)`. -/
theorem remark_18_6_6_viewpoint_equivalence (τ : Module.End F V) (g : Polynomial F) (α : V) :
    (g • (Module.AEval.of F V τ α) =
        Module.AEval.of F V τ (polynomialSmul τ g α)) ∧
      (aeval (smulEnd : Module.End F V) g : Module.End F V) α = g • α :=
  sorry

end AnnihilatingPolynomial

end
