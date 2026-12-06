/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AlgebraTower

/-!
# Theorem 16.10.3

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 460.




The product family `α_i β_j` is the scalar-tower basis `b i • c j` of mathlib's
`Module.Basis.smulTower'`, reindexed so that the pair `(i, j)` ranges over `ι × κ`; the
degree equality is mathlib's `Module.finrank_mul_finrank`, stated here in the source order
`(E:F) = (E:K)(K:F)`.
The source's finite index sets are generalized to arbitrary index types `ι`, `κ`; the finiteness
and degree clauses carry `[Finite ι] [Finite κ]`. The ambient tower data are typeclass binders of
each declaration, so that the call surface is the plain `towerBasis b c`.
-/

@[expose] public section

namespace Ch16

open Module

universe u v w

variable {ι : Type v} {κ : Type w}

/-- Theorem 16.10.3: if `E` is an extension of `K` with `K`-basis `{β_j}` and `K` is an
extension of `F` with `F`-basis `{α_i}`, then the products `α_i β_j`, indexed by the pair type
`ι × κ` in that order, form a basis for `E` over `F`; here `ι` indexes the `α_i` basis `b` and
`κ` indexes the `β_j` basis `c`. The tower data `F`, `K`, `E` and the `Algebra` and
`IsScalarTower` instances are typeclass binders, so the construction is written `towerBasis b c`
with `F`, `K`, `E` inferred, and its value at `(i, j)` is recorded in `towerBasis_apply`. -/
noncomputable def towerBasis (F K E : Type u) [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (b : Basis ι F K) (c : Basis κ K E) : Basis (ι × κ) F E :=
  (b.smulTower' c).reindex (Equiv.prodComm κ ι)

/-- Theorem 16.10.3, value of the product family: the `(i, j)`-th element of `towerBasis b c` is
the product `α_i β_j`, written in scalar-tower form as `b i • c j`. -/
theorem towerBasis_apply (F K E : Type u) [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (b : Basis ι F K) (c : Basis κ K E) (i : ι) (j : κ) :
    towerBasis F K E b c (i, j) = b i • c j := sorry

/-- Theorem 16.10.3, product form: the `(i, j)`-th element of `towerBasis b c` is the algebra
product `α_i β_j` in `E`, the algebra product `algebraMap K E (b i) * c j` for the
algebra structures `F → K → E`. -/
theorem towerBasis_apply_eq_mul (F K E : Type u) [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (b : Basis ι F K) (c : Basis κ K E) (i : ι) (j : κ) :
    towerBasis F K E b c (i, j) = algebraMap K E (b i) * c j := sorry

/-- Theorem 16.10.3 (1): if `E` has a finite `K`-basis and `K` has a finite `F`-basis, then `E` is
a finite extension of `F`. -/
theorem finiteDimensional (F K E : Type u) [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    [Finite ι] [Finite κ] (b : Basis ι F K) (c : Basis κ K E) :
    FiniteDimensional F E := sorry

/-- Theorem 16.10.3 (2): the degree is multiplicative in a tower of finite extensions,
`(E:F) = (E:K) * (K:F)`, for the bases `b` of `K` over `F` and `c` of `E` over `K`. -/
theorem finrank_eq_mul (F K E : Type u) [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    [Finite ι] [Finite κ] (b : Basis ι F K) (c : Basis κ K E) :
    finrank F E = finrank F K * finrank K E := sorry

end Ch16

-- Canonical mathlib owners of the product basis and the tower law, reused above.
#check @Module.Basis.smulTower'
#check @Module.finrank_mul_finrank
