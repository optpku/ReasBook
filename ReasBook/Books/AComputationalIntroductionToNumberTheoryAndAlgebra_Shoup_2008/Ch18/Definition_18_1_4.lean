/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_3_Hankel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_4_HankelSystem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

/-!
# Definition 18.1.4 (Shoup, §18.1): minimal polynomials by Gaussian elimination

The source passage is a methodological remark: the minimal polynomial of a linearly generated
scalar sequence is obtainable by Gaussian elimination, because the trailing coefficient row of
its minimal polynomial is the unique solution of the Hankel linear system `v * A = w` of
Exercise 18.1.3. This module states that reduction at the minimal-polynomial degree
`m = φ.natDegree > 0`, using the existing explicit data owners `hankelMatrix`,
`hankelLastRow`, `negativeCoeffRow` and the predicate `IsHankelSolution`.

The passage gives no cost model for Gaussian elimination and no formalizable efficiency claim, so
the comparison with the later sections' algorithms is not stated.
-/

public section

open Polynomial Matrix

namespace GeneratingPolynomial

universe u

variable {F : Type u} [Field F]

/-- **Definition 18.1.4** (Shoup, §18.1). Computing the minimal polynomial of a scalar linearly
generated sequence `Ψ : ℕ → F` reduces to solving a Hankel linear system by Gaussian elimination:
if `φ` is the minimal polynomial of `Ψ` with `m = φ.natDegree > 0`, then the system
`x * hankelMatrix Ψ m = hankelLastRow Ψ m` has exactly one solution, namely the trailing
coefficient row `(-φ.coeff 0, …, -φ.coeff (m-1))` of `φ`. -/
theorem hankelSolution_unique_at_minimalDegree {Ψ : ℕ → F} {φ : F[X]}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < φ.natDegree) :
    ∃! c : Fin φ.natDegree → F, IsHankelSolution Ψ φ.natDegree c :=
  sorry

/-- Companion of Definition 18.1.4: the explicit trailing coefficient row
`negativeCoeffRow φ φ.natDegree` is a solution of the Hankel system at the minimal-polynomial
degree. -/
theorem negativeCoeffRow_isHankelSolution_minimalDegree {Ψ : ℕ → F} {φ : F[X]}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < φ.natDegree) :
    IsHankelSolution Ψ φ.natDegree (negativeCoeffRow φ φ.natDegree) :=
  sorry

/-- Companion of Definition 18.1.4: uniqueness form of the reduction — every solution of the
Hankel system at the minimal-polynomial degree equals the trailing coefficient row of `φ`. -/
theorem eq_negativeCoeffRow_of_hankelSolution_minimalDegree {Ψ : ℕ → F} {φ : F[X]}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < φ.natDegree)
    {c : Fin φ.natDegree → F} (hc : IsHankelSolution Ψ φ.natDegree c) :
    c = negativeCoeffRow φ φ.natDegree :=
  sorry

end GeneratingPolynomial

end

public section
namespace ANTLocal.Ch18
open Polynomial ANTLocal.Computation

/-- Test a candidate order d by a rectangular linear system in the first 2M vectors. -/
theorem finitePrefixGaussianRecurrence {F : Type*} [Field F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (M d : ℕ) (hd : d ≤ M)
    (hφ : sequenceMinpoly (F := F) s ≠ 0) (hM : (sequenceMinpoly (F := F) s).natDegree ≤ M)
    (c : Fin d → F) :
    (∀ i < M, ∀ j : Fin ell, s (i + d) j = ∑ r : Fin d, c r * s (i + r.val) j) ↔
      generates ((X : F[X]) ^ d - ∑ r : Fin d, C (c r) * X ^ r.val) s := by sorry

/-- Gaussian elimination at successive candidate orders returns the first solvable recurrence. -/
theorem finitePrefixGaussianMinpolyExecution :
    ∃ code : FieldRAM.Program,
      ∀ (F : Type*) [Field F] (M ell : ℕ) (s : ℕ → Fin ell → F),
        0 < M → 0 < ell → sequenceMinpoly (F := F) s ≠ 0 →
        (sequenceMinpoly (F := F) s).natDegree ≤ M →
        ∃ fuel ops space : ℕ,
          FieldRAM.Executes code
            ⟨[M, ell], (List.ofFn (fun i : Fin (2 * M) => List.ofFn (s i.val))).flatten⟩
            ⟨[], polynomialCoefficients (sequenceMinpoly (F := F) s)⟩ fuel ops space := by sorry

end ANTLocal.Ch18
end
