/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction

/-!
# Theorem 18.6.5 (Shoup §18.6, quoted internally as Theorem 18.10)

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6 "The algebra
of linear transformations"): let `τ ∈ L_F(V)` and let `⊙` be the associated scalar
multiplication `g ⊙ α = g(τ)(α)` making `V` into an `F[X]`-module. Let `α ∈ V` and let
`f ∈ F[X]` be a monic irreducible polynomial with `f^e ⊙ α = 0` but `f^(e-1) ⊙ α ≠ 0` for
some integer `e ≥ 1`. Then `f^e` is the minimal polynomial `φ_{τ,α}` of `α` under `τ`.

The reusable owners `annIdealUnder`, `minimalPolyUnder`, `IsMinimalPolyUnder` and their
companions live in the same-directory sibling `Ch18/Theorem_18_6_4_Cyclic.lean`, and the raw
operation `⊙` is `AnnihilatingPolynomial.polynomialSmul` from
`Ch18/Definition_18_6_3_ScalarAction.lean`. The main labeled entry uses the canonical
`aeval`/`•` spelling; the `⊙`-form bridge and the endomorphism specialization recover the
source's literal presentation.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- Theorem 18.6.5 (Shoup, §18.6; quoted internally as Theorem 18.10). Let `τ : A` act on the
`F`-module `V` compatibly with the `F`-structure, and let `α ∈ V`. Let `f : F[X]` be monic and
irreducible and let `e ≥ 1` be an integer with `f^e ⊙ α = 0` but `f^(e-1) ⊙ α ≠ 0`, i.e.
`(aeval τ (f^e)) • α = 0` and `(aeval τ (f^(e-1))) • α ≠ 0` under the source scalar
multiplication `g ⊙ α = g(τ)(α)`. Then `f^e` is the minimal polynomial `φ_{τ,α}` of `α` under
`τ`, i.e. `IsMinimalPolyUnder τ α (f^e)`. -/
theorem minimalPolyUnder_of_irreducible_pow (τ : A) (α : V) (f : Polynomial F) (e : ℕ)
    (hfmonic : f.Monic) (hfirr : Irreducible f) (he : 1 ≤ e)
    (hann : (aeval τ (f ^ e) : A) • α = 0)
    (hmin : (aeval τ (f ^ (e - 1)) : A) • α ≠ 0) :
    IsMinimalPolyUnder τ α (f ^ e) :=
  sorry

/-- `⊙`-form bridge for Theorem 18.6.5, recovering the literal source phrasing: in the source
scalar multiplication `g ⊙ α = g(τ)(α)` of Definition 18.6.3 (here
`AnnihilatingPolynomial.polynomialSmul`), a monic irreducible `f : F[X]` with `f^e ⊙ α = 0`
and `f^(e-1) ⊙ α ≠ 0` for `e ≥ 1` has `f^e` as the minimal polynomial of `α` under `τ`. -/
theorem minimalPolyUnder_of_irreducible_pow_smul (τ : A) (α : V) (f : Polynomial F) (e : ℕ)
    (hfmonic : f.Monic) (hfirr : Irreducible f) (he : 1 ≤ e)
    (hann : polynomialSmul τ (f ^ e) α = 0)
    (hmin : polynomialSmul τ (f ^ (e - 1)) α ≠ 0) :
    IsMinimalPolyUnder τ α (f ^ e) :=
  sorry

/-- Source specialization of Theorem 18.6.5 to the endomorphism algebra `Module.End F V`,
recovering the source's `τ ∈ L_F(V)`: a monic irreducible `f : F[X]` with `f^e(τ)(α) = 0` and
`f^(e-1)(τ)(α) ≠ 0` for `e ≥ 1` has `f^e` as the minimal polynomial of `α` under `τ`. -/
theorem minimalPolyUnder_end_of_irreducible_pow (τ : Module.End F V) (α : V) (f : Polynomial F)
    (e : ℕ) (hfmonic : f.Monic) (hfirr : Irreducible f) (he : 1 ≤ e)
    (hann : (aeval τ (f ^ e)) α = 0)
    (hmin : (aeval τ (f ^ (e - 1))) α ≠ 0) :
    IsMinimalPolyUnder τ α (f ^ e) :=
  sorry

end AnnihilatingPolynomial

end
