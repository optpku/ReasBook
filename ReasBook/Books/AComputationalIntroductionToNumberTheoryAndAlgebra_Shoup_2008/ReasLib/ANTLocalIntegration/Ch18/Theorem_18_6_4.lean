/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Theorem 18.6.4 (Shoup §18.6, quoted internally as Theorem 18.9)

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6 "The algebra
of linear transformations"): let `τ ∈ L_F(V)`, with `·` the associated scalar multiplication
`g · α = g(τ)(α)`. Let `α ∈ V` have minimal polynomial `f ∈ F[X]` under `τ`, and let
`β ∈ V` have minimal polynomial `g ∈ F[X]` under `τ`. If `gcd(f, g) = 1`, then
`⟨α⟩_τ ∩ ⟨β⟩_τ = {0}`, and `α + β` has minimal polynomial `f * g` under `τ`.

The reusable owner `cyclicSubmodule`, `minimalPolyUnder`, `IsMinimalPolyUnder` and their
companions live in the same-directory sibling `Ch18/Theorem_18_6_4_Cyclic.lean`. Here the two
independent source conclusions are split into clause `(1)` (the cyclic submodules are disjoint)
and clause `(2)` (the minimal polynomial of `α + β` is `f * g`). Both clauses take `f` and `g`
pinned to the canonical generators `IsMinimalPolyUnder τ α f` and `IsMinimalPolyUnder τ β g`,
together with `f.Monic` and `g.Monic`; the monicity deliberately excludes the `AnnsAllUnder`
zero branch and noncanonical representatives, so `f` and `g` are exactly the source's minimal
polynomials. The coprimality hypothesis `gcd(f, g) = 1` is `IsCoprime f g`.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- **Theorem 18.6.4 (1)** (Shoup, §18.6, quoted internally as Theorem 18.9). Let `τ : A` act
on the `F`-module `V` compatibly with the `F`-structure, and let `f, g : F[X]` be the minimal
polynomials of `α, β ∈ V` under `τ`, asserted by `IsMinimalPolyUnder τ α f` and
`IsMinimalPolyUnder τ β g` together with `f.Monic` and `g.Monic`. If `f` and `g` are coprime,
`IsCoprime f g`, then the cyclic submodules `⟨α⟩_τ` and `⟨β⟩_τ` intersect trivially, i.e.
`⟨α⟩_τ ∩ ⟨β⟩_τ = {0}`, formalized as
`Disjoint (cyclicSubmodule τ α : Submodule F V) (cyclicSubmodule τ β)`. -/
theorem disjoint_cyclicSubmodule_of_isCoprime (τ : A) {α β : V} {f g : Polynomial F}
    (hα : IsMinimalPolyUnder τ α f) (hβ : IsMinimalPolyUnder τ β g)
    (hf : f.Monic) (hg : g.Monic) (hcop : IsCoprime f g) :
    Disjoint (cyclicSubmodule τ α : Submodule F V) (cyclicSubmodule τ β) :=
  sorry

/-- **Theorem 18.6.4 (2)** (Shoup, §18.6, quoted internally as Theorem 18.9). Let `τ : A` act
on the `F`-module `V` compatibly with the `F`-structure, and let `f, g : F[X]` be the minimal
polynomials of `α, β ∈ V` under `τ`, asserted by `IsMinimalPolyUnder τ α f` and
`IsMinimalPolyUnder τ β g` together with `f.Monic` and `g.Monic`. If `f` and `g` are coprime,
`IsCoprime f g`, then `α + β` has minimal polynomial `f * g` under `τ`, i.e.
`IsMinimalPolyUnder τ (α + β) (f * g)`. -/
theorem isMinimalPolyUnder_add_of_isCoprime (τ : A) {α β : V} {f g : Polynomial F}
    (hα : IsMinimalPolyUnder τ α f) (hβ : IsMinimalPolyUnder τ β g)
    (hf : f.Monic) (hg : g.Monic) (hcop : IsCoprime f g) :
    IsMinimalPolyUnder τ (α + β) (f * g) :=
  sorry

/-- Source specialization of clause (1) to the endomorphism algebra `A := Module.End F V`,
recovering the source's `τ ∈ L_F(V)`: coprime minimal polynomials give disjoint cyclic
submodules. -/
theorem disjoint_cyclicSubmodule_end_of_isCoprime (τ : V →ₗ[F] V) {α β : V}
    {f g : Polynomial F}
    (hα : IsMinimalPolyUnder τ α f)
    (hβ : IsMinimalPolyUnder τ β g) (hf : f.Monic) (hg : g.Monic)
    (hcop : IsCoprime f g) :
    Disjoint (cyclicSubmodule τ α : Submodule F V) (cyclicSubmodule τ β) :=
  sorry

/-- Source specialization of clause (2) to the endomorphism algebra `A := Module.End F V`,
recovering the source's `τ ∈ L_F(V)`: `α + β` has minimal polynomial `f * g` under `τ`. -/
theorem isMinimalPolyUnder_end_add_of_isCoprime (τ : V →ₗ[F] V) {α β : V}
    {f g : Polynomial F}
    (hα : IsMinimalPolyUnder τ α f)
    (hβ : IsMinimalPolyUnder τ β g) (hf : f.Monic) (hg : g.Monic)
    (hcop : IsCoprime f g) :
    IsMinimalPolyUnder τ (α + β) (f * g) :=
  sorry

/-- The coprime result includes the zero convention: a zero minimal polynomial is coprime
only to a unit, whose normalized representative is one and whose vector is zero. -/
theorem cyclicSubmodule_disjoint_minpoly_add (τ : A) {α β : V} {f g : Polynomial F}
    (hα : IsMinimalPolyUnder τ α f) (hβ : IsMinimalPolyUnder τ β g)
    (hcop : IsCoprime f g) :
    Disjoint (cyclicSubmodule τ α : Submodule F V) (cyclicSubmodule τ β) ∧
      IsMinimalPolyUnder τ (α + β) (f * g) :=
  sorry

end AnnihilatingPolynomial

end
