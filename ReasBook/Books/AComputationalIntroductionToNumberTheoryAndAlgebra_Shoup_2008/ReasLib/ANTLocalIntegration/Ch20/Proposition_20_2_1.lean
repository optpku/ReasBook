/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_2_1_Remainder
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

/-!
# Proposition 20.2.1: recovering `φ` from its remainder modulo `f`

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.2,
`Proposition 20.2.1`): let `f ∈ F[X]` be a monic polynomial of degree `ℓ > 0`,
`E := F[X]/(f) = F[ξ]` with `ξ := [X]_f`, and let `α ∈ E`. The minimal polynomial
`φ = [minpoly F α]` has degree `k := (minpoly F α).natDegree`. Its value `φ(ξ)` is
represented as `[g]_f` for `g := φ %ₘ f` of degree `< ℓ`; moreover `φ(ξ) = [φ]_f`,
hence `φ ≡ g (mod f)`. In particular (both `φ` and `f` are monic):
* if `k < ℓ`, then `g = φ`;
* if `k = ℓ`, then `g = φ - f`.

In either case `φ` is recovered from `g` with `O(ℓ)` operations in `F`, and `φ(ξ)` is the
residue of `g`. Here `E` is `AdjoinRoot f`, `ξ` is `AdjoinRoot.root f`, `[φ]_f` is
`AdjoinRoot.mk f φ`, and `g` is the explicit `Polynomial.remainderRepresentative f φ`.
The generic `modByMonic` facts live in `Ch20.Proposition_20_2_1_Remainder`; the hypothesis
`f ∣ minpoly F α` is carried because `f` divides `minpoly F α` when `α` lies in the image of
`F[X]` in `F[X]/(f)` (the source's `φ` case), but not for a general `α ∈ E`.
-/

open Polynomial

public section

namespace MinimalPolynomialQuotient

/-- Proposition 20.2.1: `φ(ξ) = [φ]_f` for `φ = minpoly F α`, i.e. the evaluation
`aeval (root f) (minpoly F α)` in `E = F[X]/(f)` is the residue class
`AdjoinRoot.mk f (minpoly F α)`; the canonical residue identity is
`AdjoinRoot.aeval_root_eq_mk`. -/
theorem minpoly_aeval_eq_mk {F : Type u} [Field F] (f : F[X]) (α : AdjoinRoot f) :
    aeval (AdjoinRoot.root f) (minpoly F α) = AdjoinRoot.mk f (minpoly F α) :=
  sorry

/-- Proposition 20.2.1: since `φ(ξ) = [φ]_f`, the value `φ(ξ)` is represented as `[g]_f`
for `g = φ %ₘ f`: `AdjoinRoot.mk f (remainderRepresentative f (minpoly F α))
= AdjoinRoot.mk f (minpoly F α)`. -/
theorem mk_remainderRepresentative_minpoly {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (h0 : 0 < f.natDegree) (α : AdjoinRoot f) (hα : f ∣ minpoly F α) :
    AdjoinRoot.mk f (remainderRepresentative f (minpoly F α))
      = AdjoinRoot.mk f (minpoly F α) :=
  sorry

/-- Proposition 20.2.1: `g = φ %ₘ f = minpoly F α %ₘ f` has degree less than `ℓ = f.natDegree`
when `f` is monic of positive degree. -/
theorem remainderRepresentative_minpoly_natDegree_lt {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (h0 : 0 < f.natDegree) (α : AdjoinRoot f) :
    (remainderRepresentative f (minpoly F α)).natDegree < f.natDegree :=
  sorry

/-- Proposition 20.2.1: the congruence `φ ≡ g (mod f)`, i.e.
`minpoly F α ≡ minpoly F α %ₘ f (mod f)`. -/
theorem remainderRepresentative_minpoly_sub_dvd {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (α : AdjoinRoot f) :
    f ∣ minpoly F α - remainderRepresentative f (minpoly F α) :=
  sorry

/-- Proposition 20.2.1: if `k < ℓ`, then `g = minpoly F α`, i.e. the minimal polynomial is
already its own representative modulo `f`. -/
theorem eq_remainderRepresentative_minpoly_of_natDegree_lt {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (α : AdjoinRoot f) (hk : (minpoly F α).natDegree < f.natDegree) :
    remainderRepresentative f (minpoly F α) = minpoly F α :=
  sorry

/-- Proposition 20.2.1, `k = ℓ` case: if `f ∣ minpoly F α` and
`(minpoly F α).natDegree = f.natDegree`, then `g = minpoly F α - f`. -/
theorem eq_remainderRepresentative_minpoly_of_natDegree_eq {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (α : AdjoinRoot f) (hα : f ∣ minpoly F α)
    (hk : (minpoly F α).natDegree = f.natDegree) :
    remainderRepresentative f (minpoly F α) = minpoly F α - f :=
  sorry

/-- Proposition 20.2.1: `φ = minpoly F α` is recovered from `g = minpoly F α %ₘ f` as `g`
(when `k < ℓ`) or as `g + f` (when `k = ℓ`). -/
theorem minpoly_eq_remainderRepresentative_or_add {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (h0 : 0 < f.natDegree) (α : AdjoinRoot f)
    (hk : (minpoly F α).natDegree ≤ f.natDegree) :
    minpoly F α = remainderRepresentative f (minpoly F α) ∨
      minpoly F α = remainderRepresentative f (minpoly F α) + f :=
  sorry

/-- When the degrees coincide, the quotient is the leading coefficient. -/
theorem minpoly_eq_remainderRepresentative_add_C_mul {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (h0 : 0 < f.natDegree) (α : AdjoinRoot f)
    (hk : (minpoly F α).natDegree = f.natDegree) :
    minpoly F α = remainderRepresentative f (minpoly F α) +
      C (minpoly F α).leadingCoeff * f :=
  sorry

/-- Equal degree and monicity give the second source recovery case for every α. -/
theorem remainder_of_minpoly_equal_degree {F : Type*} [Field F] (f : F[X])
    (hf : f.Monic) (h0 : 0 < f.natDegree) (α : AdjoinRoot f)
    (hk : (minpoly F α).natDegree = f.natDegree) :
    remainderRepresentative f (minpoly F α) = minpoly F α - f := by sorry

end MinimalPolynomialQuotient

end

@[expose] public section
open Polynomial ANTLocal.Computation
namespace MinimalPolynomialQuotient
theorem minpoly_recovery_linear_field_cost :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] (f g : F[X]) (k : ℕ), f.Monic →
        0 < f.natDegree → k ≤ f.natDegree → g.degree < f.degree →
        ∃ out : FieldRAM.Output F,
          polynomialOutput out (if k < f.natDegree then g else g+f) ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [k] [f,g]) out
            (C*f.natDegree) (C*(f.natDegree+1)) := by sorry
end MinimalPolynomialQuotient
