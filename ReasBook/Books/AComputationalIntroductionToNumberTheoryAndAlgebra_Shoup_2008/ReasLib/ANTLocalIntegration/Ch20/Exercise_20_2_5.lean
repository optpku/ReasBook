/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

/-!
# Exercise 20.2.5: evaluating the conjugate product at `ξ`

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.2,
"Computing minimal polynomials in `F[X]/(f)`"): in the finite-field setting `F[X]/(f) = F[ξ]`
with `ξ := [X]_f`, let `α ∈ E := F[X]/(f)` and let `φ := minpoly F α` have degree
`k := φ.natDegree`. Formula (20.1) reads `φ(Y) = ∏_{i = 0}^{k - 1} (Y - α ^ (q ^ i))`, and
substituting `ξ` for `Y` gives `φ(ξ) = ∏_{i = 0}^{k - 1} (ξ - α ^ (q ^ i))`. Since
`φ(ξ) = [φ]_f` is represented by `g := φ %ₘ f` of degree below `ℓ := f.natDegree`, we have
`φ ≡ g (mod f)`; if `k < ℓ` then `g = φ`, and if `k = ℓ` and `f ∣ φ` (so that `α` generates
`E = F[X]/(f)` over `F`) then `g = φ - f`, so `φ` is recovered from `g` by adding at most one
copy of `f`. The recovery facts are generic over a monic `f` and are owned by Proposition 20.2.1:
`eq_remainderRepresentative_minpoly_of_natDegree_lt` gives the `k < ℓ` case and
`eq_remainderRepresentative_minpoly_of_natDegree_eq` gives the `g = φ - f` case.

Here `ξ` is `AdjoinRoot.root f`, `[φ]_f` is `AdjoinRoot.mk f φ`, the order `q` of `F` is
`Fintype.card F`, and the conjugate `α ^ (q ^ i)` is `σ ^ [i] α` for the `q`-th power map
`σ := FiniteField.frobeniusAlgEquivOfAlgebraic F (AdjoinRoot f)`. The `E[X]` identity (20.1)
itself is owned by Exercise 20.2.3/20.2.4. The operation counts `O(k)`, `O(k ℓ²)` and `O(ℓ)`
in the source are prose commentary about algorithms and are not formalized here.
-/

open Polynomial

/- Exercise 20.2.5 (1): main entry, substituting `ξ := AdjoinRoot.root f` for `Y` in (20.1), where
`φ := minpoly F α`, `k := φ.natDegree` and `q := Fintype.card F`, gives
`φ(ξ) = ∏_{i < k} (ξ - α ^ (q ^ i))`. -/
#check @MinimalPolynomialQuotient.aevalRoot_minpoly_eq_prod_pow

namespace MinimalPolynomialQuotient

public section

/-- Exercise 20.2.5 (2): generator case `k < ℓ`. For a finite field `F`, irreducible
`f ∈ F[X]` of positive degree, and the generator `ξ := AdjoinRoot.root f` of
`E := F[X]/(f)`, the representative `g := remainderRepresentative f (minpoly F ξ)` of
`φ(ξ) = [φ]_f` is `φ = minpoly F ξ` itself whenever `k := φ.natDegree < ℓ := f.natDegree`. -/
theorem exercise_20_2_5_remainderRepresentative_minpoly_root_of_natDegree_lt {F : Type u}
    [Field F] [Fintype F] {f : F[X]} [Fact (Irreducible f)] (h0 : 0 < f.natDegree)
    (hk : (minpoly F (AdjoinRoot.root f)).natDegree < f.natDegree) :
    remainderRepresentative f (minpoly F (AdjoinRoot.root f))
      = minpoly F (AdjoinRoot.root f) :=
  sorry

/-- Exercise 20.2.5 (3): generator case `k = ℓ`. For a finite field `F`, irreducible
`f ∈ F[X]` of positive degree, and `ξ := AdjoinRoot.root f`, monicity gives
`minpoly F ξ = f` via `AdjoinRoot.minpoly_root`, hence `f ∣ minpoly F ξ`; when
`k := (minpoly F ξ).natDegree = ℓ := f.natDegree`, Proposition 20.2.1 gives
`g = φ - f` for `g := remainderRepresentative f φ`. -/
theorem exercise_20_2_5_remainderRepresentative_minpoly_root_of_natDegree_eq {F : Type u}
    [Field F] [Fintype F] {f : F[X]} [Fact (Irreducible f)] (h0 : 0 < f.natDegree)
    (hk : (minpoly F (AdjoinRoot.root f)).natDegree = f.natDegree) :
    remainderRepresentative f (minpoly F (AdjoinRoot.root f))
      = minpoly F (AdjoinRoot.root f) - f :=
  sorry

end

end MinimalPolynomialQuotient


@[expose] public section
open Polynomial ANTLocal.Computation

namespace MinimalPolynomialQuotient

/-- The actual k conjugates, supplied to the product stages. -/
noncomputable def minpolyConjugates {F : Type*} [Field F] [Fintype F]
    {f : F[X]} (alpha : AdjoinRoot f) : List (AdjoinRoot f) :=
  List.ofFn fun i : Fin (minpoly F alpha).natDegree ↦
    alpha ^ (Fintype.card F ^ i.val)

noncomputable def extensionCoordinates {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (alpha : AdjoinRoot f) : List F :=
  List.ofFn fun i : Fin f.natDegree ↦ (AdjoinRoot.modByMonicHom hf alpha).coeff i.val

noncomputable def conjugateInput {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) (alpha : AdjoinRoot f) : FieldRAM.Input F :=
  ⟨[f.natDegree,(minpoly F alpha).natDegree], polynomialCoefficients f ++
    ((minpolyConjugates alpha).map (extensionCoordinates hf)).flatten⟩

/-- The direct polynomial product and the evaluation product, with field
operations counted in E, then with the explicit F-coordinate representation. -/
theorem minpoly_from_conjugates_field_programs :
    ∃ (directE evaluateE directF evaluateF : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]) [Fact (Irreducible f)]
        (hf : f.Monic) (alpha : AdjoinRoot f),
        let ell := f.natDegree
        let k := (minpoly F alpha).natDegree
        let conjugates := minpolyConjugates alpha
        (∃ out : FieldRAM.Output (AdjoinRoot f),
          polynomialOutput out ((minpoly F alpha).map (algebraMap F (AdjoinRoot f))) ∧
          FieldRAM.ComputesWithWorkspace directE ⟨[k],conjugates⟩ out
            (C*k^2) (C*(k+1))) ∧
        (∃ out : FieldRAM.Output (AdjoinRoot f), out.naturals = [] ∧
          out.fields = [aeval (AdjoinRoot.root f) (minpoly F alpha)] ∧
          FieldRAM.ComputesWithWorkspace evaluateE ⟨[k],AdjoinRoot.root f :: conjugates⟩ out
            (C*k) C) ∧
        (∃ out : FieldRAM.Output F, polynomialOutput out (minpoly F alpha) ∧
          FieldRAM.ComputesWithWorkspace directF (conjugateInput hf alpha) out
            (C*k^2*ell^2) (C*(k+1)*(ell+1))) ∧
        (∃ out : FieldRAM.Output F,
          polynomialOutput out ((minpoly F alpha) %ₘ f) ∧
          FieldRAM.ComputesWithWorkspace evaluateF (conjugateInput hf alpha) out
            (C*k*ell^2) (C*(ell+1))) := by sorry

/-- Recover the polynomial by one pass on the representative and f. -/
theorem minpoly_recovery_field_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]) [Fact (Irreducible f)]
        (hf : f.Monic) (alpha : AdjoinRoot f),
        let k := (minpoly F alpha).natDegree
        let g := (minpoly F alpha) %ₘ f
        minpoly F alpha = (if k < f.natDegree then g else g+f) ∧
        ∃ out : FieldRAM.Output F, polynomialOutput out (minpoly F alpha) ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [k] [f,g]) out
            (C*f.natDegree) (C*(f.natDegree+1)) := by sorry

end MinimalPolynomialQuotient
