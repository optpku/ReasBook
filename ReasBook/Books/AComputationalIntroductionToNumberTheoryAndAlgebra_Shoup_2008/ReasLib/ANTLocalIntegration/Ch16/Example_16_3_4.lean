/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_3_1_FixedPoints
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Example 16.3.4

"A computational introduction to number theory and algebra", §16.3, where this example appears as
Example 16.10:

> The subalgebra of `ℂ` fixed by the complex conjugation map is `ℝ`.

Here `ℂ` is the `ℝ`-algebra via `algebraMap ℝ ℂ`, and conjugation is the `ℝ`-algebra automorphism
`Complex.conjAe`. The subalgebra of fixed points is the project owner `AlgHom.fixedSubalgebra`
applied to `Complex.conjAe`; the source phrase "is `ℝ`" is expressed through the bottom subalgebra
`⊥ : Subalgebra ℝ ℂ`, whose carrier is `Set.range (algebraMap ℝ ℂ)`.
-/

open AlgHom

public section

namespace Complex

/--
Example 16.3.4 (1): the subalgebra of `ℂ` fixed by complex conjugation, namely
`AlgHom.fixedSubalgebra (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)`, is the bottom `ℝ`-subalgebra of `ℂ`.
-/
theorem fixedConjSubalgebra_eq_bot :
    AlgHom.fixedSubalgebra (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) = ⊥ := sorry

/--
Example 16.3.4 (2): the carrier of the subalgebra of `ℂ` fixed by complex conjugation is exactly
the image of `ℝ` in `ℂ` under `algebraMap ℝ ℂ`.
-/
theorem fixedConjSubalgebra_coe :
    (AlgHom.fixedSubalgebra (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) : Set ℂ) =
      Set.range (algebraMap ℝ ℂ) := sorry

/--
Example 16.3.4 (3): an element `z : ℂ` is fixed by complex conjugation if and only if it is a real
complex number, i.e. lies in the image of `algebraMap ℝ ℂ`.
-/
theorem mem_fixedConjSubalgebra_iff (z : ℂ) :
    z ∈ AlgHom.fixedSubalgebra (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) ↔
      ∃ r : ℝ, z = algebraMap ℝ ℂ r := sorry

end Complex
