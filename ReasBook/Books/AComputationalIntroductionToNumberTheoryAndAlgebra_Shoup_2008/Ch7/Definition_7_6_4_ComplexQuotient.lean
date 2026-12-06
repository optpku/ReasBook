/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The quotient ring `ℝ[X] / (X ^ 2 + 1)`

Primitive layer for Shoup's Definition 7.6.4: the canonical carrier `ComplexQuotient` is mathlib's
`AdjoinRoot (X ^ 2 + 1 : ℝ[X])`, i.e. `ℝ[X] ⧸ span {X ^ 2 + 1}`, together with the imaginary unit
`i := [X]_f`, the real-coefficient class map `realCoef r := [C r]_f`, and the class map
`mkAlgHom : ℝ[X] →+* ComplexQuotient`, i.e. the residue class map `[·]_f` of the source.

The quotient is a field (`X ^ 2 + 1` is irreducible over `ℝ`), a finite-dimensional `ℝ`-algebra of
dimension `2`, and a finite type with decidable equality. The power basis `1, i` gives the
coordinate presentation `a + b * i` used by the source's arithmetic rules.
-/

@[expose] public section

open Polynomial

namespace Ch7

namespace Definition_7_6_4

/-- The polynomial `f := X ^ 2 + 1` over `ℝ`, the modulus of the source's quotient ring. -/
noncomputable def complexPolynomial : ℝ[X] := X ^ 2 + 1

/-- The source's quotient ring `ℝ[X] / (f)` with `f := X ^ 2 + 1`. This is mathlib's canonical
`AdjoinRoot f`, i.e. `ℝ[X] ⧸ span {f}`; the abbreviation only supplies a short canonical name. -/
noncomputable abbrev ComplexQuotient : Type := AdjoinRoot complexPolynomial

/-- The polynomial `X ^ 2 + 1` is monic over `ℝ`, so it admits the canonical `AdjoinRoot` power
basis. -/
theorem complexPolynomial_monic : complexPolynomial.Monic := sorry

/-- The polynomial `X ^ 2 + 1` has degree `2`. -/
theorem natDegree_complexPolynomial : complexPolynomial.natDegree = 2 := sorry

/-- The polynomial `X ^ 2 + 1` is irreducible over `ℝ`: it has degree `2` and no real root, since
`-1` is not a square of a real number. -/
theorem complexPolynomial_irreducible : Irreducible complexPolynomial := sorry

/-- The quotient `ℝ[X] / (X ^ 2 + 1)` has decidable equality, through its class
representatives. -/
noncomputable instance instDecidableEqComplexQuotient : DecidableEq ComplexQuotient :=
  AdjoinRoot.instDecidableEq complexPolynomial

/-- The concrete carrier for a power basis of the quotient over `ℝ`: mathlib's `AdjoinRoot` power
basis of the monic polynomial `X ^ 2 + 1`. -/
noncomputable def powerBasisData : PowerBasis ℝ (AdjoinRoot complexPolynomial) :=
  AdjoinRoot.powerBasis' complexPolynomial_monic

/-- The power basis `1, i` of the quotient over `ℝ`, built from `powerBasisData` by explicit
transport along the carrier abbreviation `ComplexQuotient`. -/
noncomputable def powerBasis : PowerBasis ℝ ComplexQuotient :=
  powerBasisData

/-- The canonical class map (residue class) `ℝ[X] →+* ℝ[X] / (X ^ 2 + 1)`. -/
noncomputable def mkAlgHom : ℝ[X] →+* ComplexQuotient :=
  AdjoinRoot.mk complexPolynomial

/-- The source's imaginary unit `i := [X]_f`, the class of `X` modulo `X ^ 2 + 1`. -/
noncomputable def i : ComplexQuotient := AdjoinRoot.root complexPolynomial

/-- The source's embedding of real coefficients `r ↦ [C r]_f`. -/
noncomputable def realCoef (r : ℝ) : ComplexQuotient := mkAlgHom (C r)

/-- The real-coefficient embedding sends `1` to the class of `1`. -/
theorem realCoef_one : realCoef 1 = 1 := sorry

/-- The concrete real-coefficient ring map `ℝ →+* ℝ[X] / (X ^ 2 + 1)`, the class map composed
with `C`. -/
noncomputable def toAlgebraData : ℝ →+* ComplexQuotient := mkAlgHom.comp C

/-- The real-coefficient ring map `ℝ →+* ℝ[X] / (X ^ 2 + 1)`, whose underlying function is
`realCoef`. -/
noncomputable def toAlgebra : ℝ →+* ComplexQuotient := toAlgebraData

/-- The underlying function of the real-coefficient ring map is `realCoef`. -/
theorem toAlgebra_apply (r : ℝ) : toAlgebra r = realCoef r := sorry

/-- The real-coefficient ring map sends `r` to the class of `C r`. -/
theorem toAlgebra_eq_realCoef (r : ℝ) : toAlgebra r = mkAlgHom (C r) := sorry

/-- The class map sends `X` to `i`. -/
theorem mkAlgHom_X : mkAlgHom X = i :=
  AdjoinRoot.mk_X

/-- The class map restricts to the real-coefficient embedding on constants. -/
theorem mkAlgHom_C (r : ℝ) : mkAlgHom (C r) = realCoef r := sorry

/-- The class map sends `X` to `i` and constants to `realCoef`, so it agrees with the evaluation of
the quotient presentation at `(r ↦ realCoef r, i)`. -/
theorem mkAlgHom_intro (r : ℝ) : mkAlgHom (C r) = realCoef r ∧ mkAlgHom X = i :=
  ⟨mkAlgHom_C r, mkAlgHom_X⟩

/-- The class of `X ^ 2 + 1` is `0` in `ℝ[X] / (X ^ 2 + 1)`. -/
theorem mkAlgHom_complexPolynomial : mkAlgHom complexPolynomial = 0 :=
  AdjoinRoot.mk_self

/-- `i ^ 2 + 1 = 0` in `ℝ[X] / (X ^ 2 + 1)`, as `X ^ 2 + 1` maps to `0`. -/
theorem i_sq_add_one : i ^ 2 + 1 = 0 := sorry

/-- `i ^ 2 = -1` in `ℝ[X] / (X ^ 2 + 1)`, as `X ^ 2 ≡ -1` modulo `X ^ 2 + 1`. -/
theorem i_sq : i ^ 2 = -1 := sorry

/-- The real-coefficient embedding is multiplicative. -/
theorem realCoef_mul (r s : ℝ) : realCoef (r * s) = realCoef r * realCoef s := sorry

/-- The real-coefficient embedding is additive. -/
theorem realCoef_add (r s : ℝ) : realCoef (r + s) = realCoef r + realCoef s := sorry

end Definition_7_6_4

end Ch7

end
