/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_7_PowAction

/-!
# Remark 21.3.7: the set `S := τ(D(n))`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 574.



Here `E = Z_p[X] / (X^r - 1)` with `ξ = [X]`, `σ_n` is the `Z_p`-algebra endomorphism
`g(ξ) ↦ g(ξ^n)` of `E`, and `τ : E → F` is the `Z_p`-algebra homomorphism sending `ξ` to a
primitive `r`-th root of unity `ζ` in a degree-`s` extension field `F` of `Z_p`.

The set `D(k)` is owned by `PowAction.locus` in the directly importable foundation module
`Ch21.Remark_21_3_7_PowAction`. This file holds the labeled source-facing entry `PowAction.image`
recovering `S := τ(D(n))`, together with its unfolding and membership companions.
-/

public section

universe u v

variable {E : Type u} [CommRing E] {F : Type v} [CommRing F]

/-- Remark 21.3.7: the set `S := τ(D(n))`, the image under `τ` of the set
`D(n) = {α : E | σ α = α ^ n}` of all elements `α ∈ E` for which `σ` acts like the `n`-power map.

`PowAction.image τ σ n` is the plain `Set.image` `τ '' PowAction.locus σ n`, the source's "image
under `τ` of the set `D(n)`". -/
def PowAction.image (τ : E →+* F) (σ : E →+* E) (n : ℕ) : Set F :=
  τ '' locus σ n

namespace PowAction

/-- Unfolding specification of `PowAction.image`: `image τ σ n = τ '' locus σ n`, i.e. `S` is the
image of the power-action locus `D(n)` under the homomorphism `τ`. -/
theorem image_def (τ : E →+* F) (σ : E →+* E) (n : ℕ) : image τ σ n = τ '' locus σ n := sorry

/-- Membership companion for `PowAction.image`, recovering the source's description of `S`: an
element `y : F` lies in `S` exactly when `y = τ α` for some `α ∈ D(n)`, i.e. some `α` with
`σ α = α ^ n`. -/
theorem mem_image (τ : E →+* F) (σ : E →+* E) (n : ℕ) (y : F) :
    y ∈ image τ σ n ↔ ∃ α, σ α = α ^ n ∧ τ α = y := sorry

end PowAction

-- Canonical mathlib API underlying Remark 21.3.7: the source's `S := τ(D(n))` is the plain set
-- image `Set.image τ (PowAction.locus σ n)`, with membership characterized by `Set.mem_image`.
#check Set.image
#check Set.mem_image

end
