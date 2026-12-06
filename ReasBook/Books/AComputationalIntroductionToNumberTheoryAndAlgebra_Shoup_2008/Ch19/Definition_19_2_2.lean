/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.IrreducibleCount

/-!
# Definition 19.2.2

For a field `F` and `ℓ ≥ 1`, the number of monic irreducible polynomials of degree `ℓ`
in `F[X]` is recorded as `Polynomial.numberOfMonicIrreducibles F ℓ`. The reusable
definition and its companion finiteness instances live in
`ReasLib/Algebra/Polynomial/IrreducibleCount.lean`.
-/

public section

universe u

/- Definition 19.2.2: for `ℓ ≥ 1`, `Π_F(ℓ)` denotes the number of monic irreducible
polynomials of degree `ℓ` in `F[X]`. -/
#check (Polynomial.numberOfMonicIrreducibles : (F : Type u) → [Field F] → ℕ → ℕ)
