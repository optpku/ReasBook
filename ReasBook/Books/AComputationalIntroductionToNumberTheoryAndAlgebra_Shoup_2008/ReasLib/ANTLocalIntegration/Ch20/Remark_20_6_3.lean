/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_3_RunningTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_2_RowNullBasis
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_6_1
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Remark 20.6.3: correctness of Algorithm B1 and its running time `O (ℓ³ + ℓ² len (q))`

Statement entry for the pipeline item labeled `Remark 20.6.3` (Shoup, *A Computational Introduction
to Number Theory and Algebra*, §20.5 "Factoring polynomials: Berlekamp's algorithm", paragraph
"Stage 1: Construct a basis for `B`", immediately after Algorithm B1). The source reads:

> The correctness of Algorithm B1 is clear from the above discussion. As for the running time:

The correctness clause is the preceding Stage-1 derivation: after building `Q := Mat_{S,S}(ρ)` and
applying Gaussian elimination, the returned row vectors `v₁, …, v_r` form a basis of the row null
space of `Q`, and the output `{βᵢ}ᵢ₌₁ʳ` defined by `Vec_S (βᵢ) = vᵢ` is a basis of the Berlekamp
subalgebra `B`. This is carried here as a thin source-facing bridge from the bundled foundation
`Berlekamp.RowNullBasis` of Remark 20.6.2, together with `Berlekamp.ker_b1Rho` /
`Berlekamp.basis_ker_b1Rho` of `Ch20/Exercise_20_6_1.lean`, reusing those owners rather than
restating them.

The running-time clause is Theorem 20.10, stated immediately after this remark:

> Theorem 20.10. Algorithm B1 uses `O (ℓ³ + ℓ² len (q))` operations in `F`.

with `ℓ = deg f` and `len (q)` the bit length of `q = |F|`. It is stated here against
`Asymptotics.IsBigO` at `Filter.atTop`, the chapter's convention for running-time estimates
(`Ch20/Proposition_20_5_12.lean`, `Ch20/Remark_20_6_7.lean`), through the concrete Stage-1 cost
owner `EdFComplexity.b1Ops` of the reusable foundation `Ch20.Remark_20_6_3_RunningTime`, with `len`
read as the repository's `Nat.size` bit-length owner.

The two clauses are the source's two independent assertions and are split below with the suffix
numbers `(1)` and `(2)`.
-/

open Filter Asymptotics Polynomial

public section

universe u

open Module

namespace Berlekamp

/-- Remark 20.6.3 (1) (source: "The correctness of Algorithm B1 is clear from the above
discussion."): Stage 1 of Algorithm B1 builds `Q = Mat_{S,S}(ρ)` for `ρ (α) = α^q − α`, applies
Gaussian elimination to obtain a coordinate-row basis `v` of the row null space
`rowNullSpace S (b1Rho f q)` of `Q`, and transports it back through `Vec_S`. Concretely, over
`E = F[X]/(f)` with the Frobenius-law side condition `hqρ : x ^ q = frobeniusAlgHom F E x`, the
outputs `βᵢ` are defined by `vᵢ = Vec_S (βᵢ)` (so `βᵢ = Vec_S⁻¹ (vᵢ)` on coordinate vectors), and
they appear as the basis `Berlekamp.basis_ker_b1Rho_rows q hqρ v` of the Berlekamp subalgebra `B`
(the transport of `v` along `Berlekamp.ker_b1Rho`, `LinearMap.ker (b1Rho f q) = B`), whose
coordinate relation `Vec_S (βᵢ) = vᵢ` is `Berlekamp.RowNullBasis.coord_apply`. The source uses the
fixed power basis `S := {ξ^(i-1)}`; the kernel transport does not depend on `S`, so an arbitrary
basis `S` indexed by `Fin r` is used here. -/
noncomputable def remark_20_6_3_correct_1 {F : Type u} [Field F] [Fintype F]
    {f : Polynomial F} (q : ℕ)
    (hqρ : ∀ x : AdjoinRoot f,
      x ^ q = FiniteField.frobeniusAlgHom F (AdjoinRoot f) x)
    {ell r : ℕ} {S : Basis (Fin ell) F (AdjoinRoot f)}
    (v : Basis (Fin r) F (rowNullSpace S (b1Rho f q))) :
    Basis (Fin r) F (berlekampSubalgebra F (AdjoinRoot f)).toSubmodule :=
  basis_ker_b1Rho_rows F f S q hqρ v

/-- Remark 20.6.3 (1), normal form of `Berlekamp.remark_20_6_3_correct_1` (1): the output basis of
Algorithm B1 is exactly the coordinate transport `basis_ker_b1Rho_rows` of the
Gaussian-elimination row basis `v` along the identification `LinearMap.ker (b1Rho f q) = B`. -/
theorem remark_20_6_3_correct_1_def {F : Type u} [Field F] [Fintype F]
    {f : Polynomial F} (q : ℕ)
    (hqρ : ∀ x : AdjoinRoot f,
      x ^ q = FiniteField.frobeniusAlgHom F (AdjoinRoot f) x)
    {ell r : ℕ} (S : Basis (Fin ell) F (AdjoinRoot f))
    (v : Basis (Fin r) F (rowNullSpace S (b1Rho f q))) :
    remark_20_6_3_correct_1 q hqρ v =
      basis_ker_b1Rho_rows F f S q hqρ v :=
  sorry

end Berlekamp

namespace EdFComplexity

/-- Remark 20.6.3 (2): the running-time clause spelled out in Theorem 20.10 (source: "As for the
running time"): Algorithm B1 uses `O (ℓ³ + ℓ² len (q))` operations in `F`, where `ℓ = deg f` and
`len (q)` is the bit length of `q = |F|`. Tying `q` to the ambient finite field as
`q = Fintype.card F` and reading `len (q)` as `Nat.size q`, the concrete Stage-1 count
`b1Ops ℓ (Nat.size (Fintype.card F))` is `=O[atTop]` of `ℓ³ + ℓ² · len (q)` as `ℓ → ∞` with `F`
fixed. The source's ambient input `f` is a monic square-free polynomial of positive degree; the
asymptotic count itself is stated in terms of the varying degree `ℓ` and is independent of `f`. -/
theorem remark_20_6_3_runningTime_2 {F : Type u} [Field F] [Fintype F] (f : F[X])
    (hf : f.Monic) (hsf : Squarefree f) (hdeg : 0 < f.natDegree) :
    (fun ℓ : ℕ ↦ (b1Ops ℓ (Nat.size (Fintype.card F)) : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3
        + (ℓ : ℝ) ^ 2 * (Nat.size (Fintype.card F) : ℝ)) :=
  sorry

end EdFComplexity
