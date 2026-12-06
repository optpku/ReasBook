/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.RingTheory.PowerBasis

/-!
# Example 16.9.2

"A computational introduction to number theory and algebra", §16.5 (*Minimal polynomials*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 458.





The quotient `F[X] / (f)` is mathlib's `AdjoinRoot f`, and `ξ = [X] mod (f)` is `AdjoinRoot.root f`.
The degree `ℓ` is `f.natDegree`, and the basis is `(AdjoinRoot.powerBasis' hf).basis`, indexed
by `Fin f.natDegree` so that the entry `i` is the source's `ξ ^ (i - 1)` (one-based `i`).
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- Example 16.9.2 (1): for a monic polynomial `f`, the minimal polynomial over `F` of the
class `ξ = [X] mod (f)` of `X` in `F[X] / (f)` is `f` itself. -/
theorem example_16_9_2_minpoly_root {F : Type u} [Field F] (f : F[X]) (hf : f.Monic) :
    minpoly F (AdjoinRoot.root f) = f := sorry

/-- Example 16.9.2 (2): the `F`-algebra `F[X] / (f)`, for a monic `f` of degree `ℓ`, has
dimension `ℓ` over `F`; degree `ℓ` is `f.natDegree`. -/
theorem example_16_9_2_finrank {F : Type u} [Field F] (f : F[X]) (hf : f.Monic) :
    Module.finrank F (AdjoinRoot f) = f.natDegree := sorry

/-- Example 16.9.2 (3): the classes `{ξ ^ (i - 1)}_{i = 1}^{ℓ}` form an `F`-basis of
`F[X] / (f)`; with zero-based index `i : Fin f.natDegree`, the basis vector is
`ξ ^ (i : ℕ)` for `ξ = AdjoinRoot.root f`. -/
theorem example_16_9_2_basis_pow {F : Type u} [CommRing F] (f : F[X]) (hf : f.Monic)
    (i : Fin f.natDegree) :
    (AdjoinRoot.powerBasis' hf).basis i = AdjoinRoot.root f ^ (i : ℕ) := sorry

/-- Example 16.9.2 (4): every `α ∈ F[X] / (f)` has a non-zero minimal polynomial over `F`. -/
theorem example_16_9_2_minpoly_ne_zero {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (α : AdjoinRoot f) : minpoly F α ≠ 0 := sorry

/-- Example 16.9.2 (5): every `α ∈ F[X] / (f)` has minimal polynomial over `F` of degree at
most `ℓ = f.natDegree`. -/
theorem example_16_9_2_minpoly_natDegree_le {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (α : AdjoinRoot f) : (minpoly F α).natDegree ≤ f.natDegree := sorry

end Ch16
