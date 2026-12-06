/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20
noncomputable def factorizationOutput {F : Type*} [Semiring F]
    (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)) : Prop :=
  out.naturals = (factors.map (fun z ↦ [z.1.natDegree+1,z.2])).flatten ∧
    out.fields = (factors.map (fun z ↦ polynomialCoefficients z.1)).flatten
def squarefreeDecomposition {F : Type*} [Field F]
    (f : F[X]) (factors : List (F[X] × ℕ)) : Prop :=
  (∀ z ∈ factors, z.1.Monic ∧ z.1 ≠ 1 ∧ Squarefree z.1 ∧ 0 < z.2) ∧
    factors.Pairwise (fun a b ↦ IsCoprime a.1 b.1 ∧ a.2 ≠ b.2) ∧
    (factors.map (fun z ↦ z.1^z.2)).prod=f
theorem squarefree_decomposition_algorithm :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
      ∀ (p w : ℕ) (f : F[X]), Nat.Prime p → 0 < w →
        Fintype.card F=p^w → f.Monic → 0 < f.natDegree →
        ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
          factorizationOutput out factors ∧ squarefreeDecomposition f factors ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [p,w] [f]) out
            (C*(f.natDegree^2+(f.natDegree*(w-1)*Nat.size p+p-1)/p))
            (C*(f.natDegree+1)^2) := by sorry
end ANTLocal.Ch20
