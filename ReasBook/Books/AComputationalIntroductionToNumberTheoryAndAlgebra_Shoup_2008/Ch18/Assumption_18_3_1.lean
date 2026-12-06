/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Assumption 18.3.1: full-rank linearly generated sequences in a finite-dimensional space

Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.3: the standing setup for
computing minimal polynomials in the more general case where the terms `αᵢ` of a sequence
`Ψ = {αᵢ}ᵢ₌₀^∞` lie in an `F`-vector space `V` rather than in `F` itself.
The source assumes:

* `V` has finite dimension `ℓ > 0` over `F`;
* `Ψ` has *full rank*: with `φ` the minimal polynomial of `Ψ` of degree `m`, the first `m` terms
  `{αᵢ}ᵢ₌₀^{m-1}` are linearly independent (which entails that `φ` is the monic
  polynomial `φ ∈ F[X]` of least degree with `φ ⋆ Ψ = 0`);
* `F` is a finite field.

The reusable owners `GeneratingPolynomial.IsGeneratingPolynomialOfSequence`,
`GeneratingPolynomial.IsMinimalPolynomial` and `GeneratingPolynomial.FullRank` come from
`Ch18.Theorem_18_3_3_AlgorithmMP`; this file only records the setup predicate, its unfolding
companion, and a data-bearing carrier `FullRankSetupCarrier` with projections.
-/

open Polynomial

public section

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
  [Fintype F] [FiniteDimensional F V]

/-- Assumption 18.3.1: the standing setup of §18.3. The sequence `Ψ : ℕ → V` has
terms in an `F`-vector space `V` of finite dimension `ℓ > 0`
(`Module.finrank F V = ℓ`). Its minimal polynomial `φ ∈ F[X]` has degree `m`
(`φ.natDegree = m`), the sequence has full rank, meaning the first `m` terms are
linearly independent (`FullRank F Ψ m`), and `F` is a finite field (`Fintype F`). -/
def FullRankSetup (F : Type u) [Field F] [Fintype F] (V : Type v) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ) : Prop :=
  0 < ℓ ∧ Module.finrank F V = ℓ ∧ φ.natDegree = m ∧
    IsMinimalPolynomial Ψ φ ∧ FullRank F Ψ m

/-- Unfolding companion for `FullRankSetup`: the setup consists exactly of positive
dimension `ℓ > 0`, `dim_F(V) = ℓ`, `deg φ = m`, `φ` a minimal polynomial of `Ψ`, and the
full-rank condition that the first `m` terms of `Ψ` are linearly independent. -/
theorem fullRankSetup_iff (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ) :
    FullRankSetup F V Ψ φ ℓ m ↔
      0 < ℓ ∧ Module.finrank F V = ℓ ∧ φ.natDegree = m ∧
        IsMinimalPolynomial Ψ φ ∧ FullRank F Ψ m :=
  sorry

/-- Atomic projection of the source hypothesis `dim_F(V) = ℓ` from `FullRankSetup`. -/
theorem FullRankSetup.finrank_eq (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) : Module.finrank F V = ℓ :=
  sorry

/-- Atomic projection of the source hypothesis `ℓ > 0` from `FullRankSetup`. -/
theorem FullRankSetup.dimension_pos (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) : 0 < ℓ :=
  sorry

/-- Atomic projection of the source hypothesis `deg φ = m` from `FullRankSetup`, where `m` is the
degree of the minimal polynomial `φ` of `Ψ`. -/
theorem FullRankSetup.minimalDegree (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) : φ.natDegree = m :=
  sorry

/-- Atomic projection of the source hypothesis that `φ` is the minimal polynomial of `Ψ`. -/
theorem FullRankSetup.minimalPolynomial (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) : IsMinimalPolynomial Ψ φ :=
  sorry

/-- Atomic projection of the full-rank hypothesis of the source: the first `m = deg φ` terms
`{αᵢ}ᵢ₌₀^{m-1}` of `Ψ` are linearly independent. -/
theorem FullRankSetup.fullRank (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) : FullRank F Ψ m :=
  sorry

/-- Data-only package of Assumption 18.3.1: the sequence `Ψ : ℕ → V` in a finite-dimensional
`F`-vector space `V` over the finite field `F`, together with its minimal polynomial `φ ∈ F[X]`,
the dimension `ℓ` of `V` over `F` and the degree `m` of `φ`. The setup hypotheses are not stored
here; they are recovered from `FullRankSetup F V P.sequence P.polynomial P.dimension P.degree`
and constructed by `mkFullRankSetup`. It is never registered as an instance. -/
structure FullRankSetupCarrier (F : Type u) [Field F] [Fintype F] (V : Type v) [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] where
  /-- The sequence `Ψ = {αᵢ}ᵢ₌₀^∞`. -/
  sequence : ℕ → V
  /-- The minimal polynomial `φ ∈ F[X]` of `Ψ`. -/
  polynomial : F[X]
  /-- The dimension `ℓ` of `V` over `F`. -/
  dimension : ℕ
  /-- The degree `m` of `φ`. -/
  degree : ℕ

/-- The structure floor of Assumption 18.3.1: package the data `Ψ : ℕ → V`, `φ ∈ F[X]`,
`ℓ` and `m` of a setup satisfying `FullRankSetup F V Ψ φ ℓ m`, producing a
`FullRankSetupCarrier`. No instance declaration refers to this structure. -/
def mkFullRankSetup (F : Type u) [Field F] [Fintype F] (V : Type v) [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h_setup : FullRankSetup F V Ψ φ ℓ m) : FullRankSetupCarrier F V :=
  { sequence := Ψ, polynomial := φ, dimension := ℓ, degree := m }

/-- Unfolding companion of the structure floor: the sequence of
`mkFullRankSetup F V Ψ φ ℓ m …` is the supplied sequence `Ψ`. -/
theorem mkFullRankSetup_sequence (F : Type u) [Field F] [Fintype F] (V : Type v) [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) :
    (mkFullRankSetup F V Ψ φ ℓ m h).sequence = Ψ :=
  sorry

/-- Unfolding companion of the structure floor: the polynomial of
`mkFullRankSetup F V Ψ φ ℓ m …` is the supplied minimal polynomial `φ`. -/
theorem mkFullRankSetup_polynomial (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) :
    (mkFullRankSetup F V Ψ φ ℓ m h).polynomial = φ :=
  sorry

/-- Unfolding companion of the structure floor: the dimension `ℓ` of
`mkFullRankSetup F V Ψ φ ℓ m …` is the supplied dimension. -/
theorem mkFullRankSetup_dimension (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) :
    (mkFullRankSetup F V Ψ φ ℓ m h).dimension = ℓ :=
  sorry

/-- Unfolding companion of the structure floor: the degree `m` of
`mkFullRankSetup F V Ψ φ ℓ m …` is the supplied degree. -/
theorem mkFullRankSetup_degree (F : Type u) [Field F] [Fintype F] (V : Type v) [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) :
    (mkFullRankSetup F V Ψ φ ℓ m h).degree = m :=
  sorry

/-- Source bridge of Assumption 18.3.1: the data `Ψ`, `φ`, `ℓ`, `m` of any setup
`FullRankSetup F V Ψ φ ℓ m` yields a carrier satisfying the setup proposition.
Since `deg φ = m`, the full-rank condition concerns the first `m` terms of `Ψ`. -/
theorem mkFullRankSetup_fullRankSetup (F : Type u) [Field F] [Fintype F] (V : Type v)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Ψ : ℕ → V) (φ : F[X]) (ℓ m : ℕ)
    (h : FullRankSetup F V Ψ φ ℓ m) :
    FullRankSetup F V (mkFullRankSetup F V Ψ φ ℓ m h).sequence
      (mkFullRankSetup F V Ψ φ ℓ m h).polynomial
      (mkFullRankSetup F V Ψ φ ℓ m h).dimension (mkFullRankSetup F V Ψ φ ℓ m h).degree :=
  sorry

end GeneratingPolynomial

end
