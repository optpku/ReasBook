/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_6_16

/-!
# Example 16.1.7: `R[X]/(f)` as an `R`-algebra

Let `R` be a commutative ring and let `f ∈ R[X]` be nonzero with unit leading
coefficient. The quotient `E := R[X]/(f)` is mathlib's `AdjoinRoot f`, which
carries the canonical `R`-algebra instance whose structure map `τ : R → E`,
`c ↦ c · 1_E`, is the coefficient map `AdjoinRoot.of f`. Its underlying ring
homomorphism is `AdjoinRoot.mk f`, and `τ c = [c]_f` is `AdjoinRoot.mk f (C c)`.

When `deg f > 0`, `τ` is injective (Example 7.6.16), so `R` is identified with
its image `τ '' R` in `E`, and `E` is viewed as an `R`-algebra via that inclusion.
Since `R` is then a subring of `E`, the structure map `algebraMap R (AdjoinRoot f)`
is injective, which is recorded in (3).

For `deg f = 0` the source notes that `E` is trivial; over a general commutative
ring this holds when `f` is a unit of `R[X]`, i.e. when the constant term is a unit
(a merely nonzero constant such as `2` in `ℤ` need not be a unit, and then `E` is
not trivial). The corner is recorded in that form, together with the faithful
`f = C a` with `a` a unit version.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch16.AdjoinRootExample

open Polynomial

/-- Example 16.1.7 (1). The `R`-algebra structure map `τ` of `E = AdjoinRoot f` sends
`c` to the residue class `[c]_f = AdjoinRoot.mk f (C c)`. `AdjoinRoot.mk f` is the ring
homomorphism underlying `τ`, so applying the canonical `Algebra R (AdjoinRoot f)`
structure map equals applying `AdjoinRoot.mk f` to the constant polynomial `C c`. -/
theorem structureMap_eq_residue {R : Type u} [CommRing R] (f : Polynomial R) (c : R) :
    (algebraMap R (AdjoinRoot f) c : AdjoinRoot f) = AdjoinRoot.mk f (Polynomial.C c) :=
  sorry

/-- Example 16.1.7 (2). The structure map `τ : R → AdjoinRoot f`, written as the underlying
ring homomorphism of `algebraMap R (AdjoinRoot f)`, is the coefficient map `AdjoinRoot.of f`
of the residue map `AdjoinRoot.mk f`. -/
theorem structureMap_eq_coefficientMap {R : Type u} [CommRing R] (f : Polynomial R) :
    (algebraMap R (AdjoinRoot f) : R →+* AdjoinRoot f) = AdjoinRoot.of f :=
  sorry

/-- Example 16.1.7 (3). If `f` is nonzero, has positive degree, and has unit leading
coefficient, the structure map `τ : R → AdjoinRoot f` is injective, so that `R` is naturally
identified with its image `τ '' R` in `E = AdjoinRoot f`. -/
theorem injective_algebraMap_of_pos_natDegree {R : Type u} [CommRing R] (f : Polynomial R)
    (nonzero : f ≠ 0) (hdeg : 0 < f.natDegree) (hunit : IsUnit f.leadingCoeff) :
    Function.Injective (algebraMap R (AdjoinRoot f)) :=
  sorry

/-- Example 16.1.7 (4). Under the hypotheses of (3), identifying `R` with its image
`τ '' R` under the embedding `τ` exhibits `R` as a subring of `E = AdjoinRoot f`, so
`E` is an `R`-algebra via the inclusion: the structure map `τ = algebraMap R (AdjoinRoot f)`
is injective, and its image is ring-equivalent to `R`. -/
theorem isEmbedding_and_algebra_via_inclusion {R : Type u} [CommRing R] (f : Polynomial R)
    (nonzero : f ≠ 0) (hdeg : 0 < f.natDegree) (hunit : IsUnit f.leadingCoeff) :
    Function.Injective (algebraMap R (AdjoinRoot f)) ∧
      Nonempty (R ≃+* (algebraMap R (AdjoinRoot f)).range) :=
  sorry

/-- Example 16.1.7 (5). The general trivial-quotient fact: if `f` is a unit of `R[X]`, then
`(f) = ⊤`, so the quotient `E = R[X]/(f)` is the trivial ring. This is the form in which the
source's degree-zero corner is faithfully stated: over a general commutative ring a merely
nonzero constant need not be a unit. -/
theorem subsingleton_of_isUnit {R : Type u} [CommRing R] (f : Polynomial R) (hf : IsUnit f) :
    Subsingleton (AdjoinRoot f) :=
  sorry

/-- Example 16.1.7 (6). The degree-zero constant case of the source: if `f = C a` with `a` a
unit of `R`, i.e. `deg f = 0` with the leading (constant) coefficient in `R*`, then the
quotient `E = R[X]/(f)` is the trivial ring. -/
theorem subsingleton_of_C_of_isUnit {R : Type u} [CommRing R] (a : R) (ha : IsUnit a) :
    Subsingleton (AdjoinRoot (Polynomial.C a)) :=
  sorry

end Ch16.AdjoinRootExample

end
