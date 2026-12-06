/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Assumption_18_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Assumption 18.3.2: reducing the degree bound to the ambient dimension

Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.3: for a full-rank
linearly generated sequence `Ψ` with minimal polynomial `φ` in an `F`-vector space `V` of finite
dimension `ℓ`, the degree of `φ` is at most `ℓ`; hence any bound `M > 0` on `deg φ` may be
replaced by the working bound `min M ℓ`.

The reusable owners `GeneratingPolynomial.FullRank` and
`GeneratingPolynomial.IsMinimalPolynomial` come from
`Ch18.Theorem_18_3_3_AlgorithmMP`, and the §18.3 setup `GeneratingPolynomial.FullRankSetup` comes
from `Ch18.Assumption_18_3_1`; this file only records the degree-bound bridge.
-/

open Polynomial

public section

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Core degree bound from full rank and the ambient dimension: if the first `m` terms of
`Ψ : ℕ → V` are linearly independent and `dim_F(V) = ℓ`, then `m ≤ ℓ`. This is the finrank bound
`LinearIndependent.fintype_card_le_finrank` for the index type `Fin m` whose `Module.Finite`
instance is supplied by `[FiniteDimensional F V]`. -/
theorem natDegree_le_finrank_of_fullRank {Ψ : ℕ → V} {m ℓ : ℕ}
    (hfull : FullRank F Ψ m) (hℓ : Module.finrank F V = ℓ) :
    m ≤ ℓ :=
  sorry

/-- Assumption 18.3.2 (1): in the standing setup of §18.3 for the full-rank sequence `Ψ` with
minimal polynomial `φ ∈ F[X]` and `dim_F(V) = ℓ`, the degree of `φ` is at most the ambient
dimension `ℓ`, i.e. `deg φ ≤ ℓ`. All the source's setup hypotheses (`0 < ℓ`, `dim_F(V) = ℓ`,
`deg φ = m`, minimality of `φ`, and full rank) are recovered from `FullRankSetup F V Ψ φ ℓ m`. -/
theorem degree_bound_of_fullRankSetup {Ψ : ℕ → V} {φ : F[X]} {ℓ m : ℕ}
    (hsetup : FullRankSetup F V Ψ φ ℓ m) :
    φ.natDegree ≤ ℓ :=
  sorry

/-- Assumption 18.3.2 (2): in the same setup, a bound `M` on the degree of `φ`, i.e.
`φ.natDegree ≤ M`, may be replaced by the working bound `min M ℓ`: we have
`φ.natDegree ≤ min M ℓ`, which is the source's "we may assume that `M ≤ ℓ`". The source's
positivity condition `M > 0` is inessential for this reduction and is therefore not assumed. -/
theorem degreeBound_normalization {Ψ : ℕ → V} {φ : F[X]} {M ℓ m : ℕ}
    (hsetup : FullRankSetup F V Ψ φ ℓ m) (hM : φ.natDegree ≤ M) :
    φ.natDegree ≤ min M ℓ :=
  sorry

/-- The normalized working bound `min M ℓ` is at most the ambient dimension `ℓ`. -/
theorem degreeBound_normalization_min_le_finrank (M ℓ : ℕ) :
    min M ℓ ≤ ℓ :=
  sorry

end GeneratingPolynomial

/- Canonical anchors used by the degree bound: a linearly independent family indexed by a finite
type is bounded in cardinality by the finrank, and the finrank is realized by `Fintype.card`. -/
-- #check @LinearIndependent.fintype_card_le_finrank
-- #check @FiniteDimensional.finrank
