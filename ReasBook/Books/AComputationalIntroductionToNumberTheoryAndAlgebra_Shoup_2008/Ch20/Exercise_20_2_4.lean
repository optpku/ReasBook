/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_2_3
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis

/-!
# Exercise 20.2.4: evaluating the minimal polynomial at the class of `X`

Section 20.2 of Shoup, *A Computational Introduction to Number Theory and Algebra*: in the
quotient `E := F[X]/(f) = F[ξ]` of the finite field `F` of order `q` by a monic irreducible
`f ∈ F[X]` of degree `ℓ > 0`, with `ξ := [X]_f`, formula (20.1) of Exercise 20.2.3 says that
the minimal polynomial `φ := minpoly F α` of `α ∈ E` satisfies
`φ(Y) = ∏_{i = 0}^{k - 1} (Y - α ^ (q ^ i))`, where `k := (minpoly F α).natDegree` and the
conjugates of `α` are `α ^ (q ^ i)`. Substituting `ξ` for `Y` gives
`φ(ξ) = ∏_{i = 0}^{k - 1} (ξ - α ^ (q ^ i))`, which evaluates `φ(ξ)` in `O(k)` operations in
`E` given the conjugates.

The statements below isolate the substitution step. In them `F` is a finite field, `f ∈ F[X]` is
irreducible with `0 < f.natDegree` as in the source's positive-degree setup, `E := AdjoinRoot f`
plays the role of the source's `F[ξ]`, and
`ξ := AdjoinRoot.root f` is the class of `X`. The element `α` lives in `E`, and the conjugates
`α ^ (q ^ i)` are the iterates of the `q`-th power map `σ` on `E`, where
`σ := FiniteField.frobeniusAlgEquivOfAlgebraic F (AdjoinRoot f)` is inferred through the named
instance `MinimalPolynomialQuotient.adjoinRoot_algebraic`. The recovery statements describe the
canonical remainder `g := minpoly F α %ₘ f`: `g = φ` when `k < ℓ`, and `g = φ - f` when
`k = ℓ`, `f` is monic, and `f ∣ φ`.
-/

open Polynomial

public section

namespace MinimalPolynomialQuotient

/-- For a monic irreducible `f ∈ F[X]` over a field `F`, the quotient `E := AdjoinRoot f = F[ξ]`
is an algebraic extension of `F`: the powers of the generator `AdjoinRoot.root f` form a basis,
so it is finite-dimensional. This is the instance used to form the `q`-th power map
`FiniteField.frobeniusAlgEquivOfAlgebraic F (AdjoinRoot f)` on `E`. -/
instance adjoinRoot_algebraic {F : Type u} [Field F] {f : F[X]} [Fact (Irreducible f)] :
    Algebra.IsAlgebraic F (AdjoinRoot f) := by
  haveI : Module.Finite F (AdjoinRoot f) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).finite
  exact Algebra.IsAlgebraic.of_finite F (AdjoinRoot f)

/-- The source's `q`-th power map `σ` on `E := AdjoinRoot f` acts as `x ↦ x ^ q`, where
`q := Fintype.card F`; hence its iterates give the conjugates `σ ^ [i] α = α ^ (q ^ i)`. -/
theorem adjoinRoot_frobenius_apply {F : Type u} [Field F] [Fintype F] {f : F[X]}
    [Fact (Irreducible f)] (α : AdjoinRoot f) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic F (AdjoinRoot f)) α
      = α ^ Fintype.card F :=
  congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F (AdjoinRoot f)) α

/-- Exercise 20.2.4: substituting `ξ := AdjoinRoot.root f` for `Y` in the identity (20.1)
of Exercise 20.2.3, the minimal polynomial `φ := minpoly F α` of
`α ∈ E := F[X]/(f) = AdjoinRoot f` evaluates at `ξ` to
`φ(ξ) = ∏_{i = 0}^{k - 1} (ξ - α ^ (q ^ i))` in `E`, where `F` is a finite field
of order `q := Fintype.card F`, `f` is irreducible with `f.natDegree = ℓ > 0` as in the
standing source setup, `k := (minpoly F α).natDegree` is the degree of `α` over `F`, and the
conjugates `α ^ (q ^ i)` are the iterates of the `q`-th power map
`σ := FiniteField.frobeniusAlgEquivOfAlgebraic F (AdjoinRoot f)`. -/
theorem exercise_20_2_4_aeval_root_minpoly_eq_prod_conjugates {F : Type u} [Field F]
    [Fintype F] {f : F[X]} [Fact (Irreducible f)] (h0 : 0 < f.natDegree)
    (α : AdjoinRoot f) :
    aeval (AdjoinRoot.root f) (minpoly F α)
      = ∏ i ∈ Finset.range (minpoly F α).natDegree,
          (AdjoinRoot.root f -
            (FiniteField.frobeniusAlgEquivOfAlgebraic F (AdjoinRoot f))^[i] α) :=
  sorry

/-- Companion to Exercise 20.2.4 in the literal `q`-power form: in `E := AdjoinRoot f = F[ξ]`
for `ξ := AdjoinRoot.root f`, `f` irreducible, and `α ∈ E`,
`φ(ξ) = ∏_{i = 0}^{k - 1} (ξ - α ^ (q ^ i))`, where `φ := minpoly F α`,
`k := (minpoly F α).natDegree` and `q := Fintype.card F`. -/
theorem aevalRoot_minpoly_eq_prod_pow {F : Type u} [Field F] [Fintype F] {f : F[X]}
    [Fact (Irreducible f)] (h0 : 0 < f.natDegree) (α : AdjoinRoot f) :
    aeval (AdjoinRoot.root f) (minpoly F α)
      = ∏ i ∈ Finset.range (minpoly F α).natDegree,
          (AdjoinRoot.root f - α ^ (Fintype.card F ^ i)) :=
  sorry

/-- Exercise 20.2.4, recovery case `k < ℓ`: with `g := minpoly F α %ₘ f`, if
`k := (minpoly F α).natDegree` is smaller than `ℓ := f.natDegree`, then
`g = minpoly F α`. -/
theorem minpoly_modByMonic_eq_of_natDegree_lt {F : Type u} [Field F] {f : F[X]}
    (hf : f.Monic) (α : AdjoinRoot f)
    (hk : (minpoly F α).natDegree < f.natDegree) :
    minpoly F α %ₘ f = minpoly F α :=
  sorry

/-- Exercise 20.2.4, recovery case `k = ℓ`: with `g := minpoly F α %ₘ f`, if
`f ∣ minpoly F α` and `k := (minpoly F α).natDegree = ℓ := f.natDegree`, then
`g = minpoly F α - f`. -/
theorem minpoly_modByMonic_eq_sub_of_natDegree_eq {F : Type u} [Field F] {f : F[X]}
    (hf : f.Monic) (α : AdjoinRoot f) (hα : f ∣ minpoly F α)
    (hk : (minpoly F α).natDegree = f.natDegree) :
    minpoly F α %ₘ f = minpoly F α - f :=
  sorry

end MinimalPolynomialQuotient

end

@[expose] public section
open Polynomial ANTLocal.Computation
namespace MinimalPolynomialQuotient
theorem evaluate_minpoly_at_root_from_conjugates :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]) [Fact (Irreducible f)]
        (α : AdjoinRoot f),
        let k := (minpoly F α).natDegree
        let conjugates := List.ofFn (fun i : Fin k ↦ α^(Fintype.card F^i.val))
        ∃ out : FieldRAM.Output (AdjoinRoot f),
          out.naturals=[] ∧ out.fields=[aeval (AdjoinRoot.root f) (minpoly F α)] ∧
          FieldRAM.ComputesWithWorkspace code ⟨[k],AdjoinRoot.root f :: conjugates⟩ out
            (C*k) C := by sorry
end MinimalPolynomialQuotient
