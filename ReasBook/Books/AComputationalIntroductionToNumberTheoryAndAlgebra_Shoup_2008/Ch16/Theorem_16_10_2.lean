/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.AlgebraTower

/-!
# Theorem 16.10.2

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*), printed as `THEOREM 16.22` in the source:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 460.









Theorem 16.10.2 (1), product basis: for `b : Basis ι F K` (the `α_i`) and `c : Basis κ K E`
(the `β_j`), mathlib's `Module.Basis.smulTower'` is a basis of `E` over `F` indexed by
`κ × ι`; by `smulTower'_apply` the pair `(j, i)` yields `b i • c j`, the product `α_i β_j`.

Theorem 16.10.2 (2), finite and degree formula: with finite index types the tower is
`FiniteDimensional F E`, and `Module.finrank_mul_finrank` gives
`finrank F K * finrank K E = finrank F E`, i.e. `(K:F)(E:K) = (E:F)`.

The closing prose restating the tower law for an intermediate field is the source's next
labelled theorem (Theorem 16.23), carried by this repository under the label
`Theorem 16.10.4`; it is not duplicated here. This item only identifies canonical notions, so
it is recorded as a labeled `#check` block rather than a new `Ch16` alias.
-/

@[expose] public section

-- Theorem 16.10.2 (1): the products `α_i β_j` form a basis of `E` over `F`.
#check @Module.Basis.smulTower'
#check @Module.Basis.smulTower'_apply

-- Theorem 16.10.2 (2): the tower law for degrees.
#check @Module.finrank_mul_finrank
