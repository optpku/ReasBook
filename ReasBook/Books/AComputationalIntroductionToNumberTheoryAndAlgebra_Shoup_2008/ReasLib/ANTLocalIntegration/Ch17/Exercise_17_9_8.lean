/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.Fast
theorem bivariate_kronecker_multiplication {R : Type*} [CommRing R] [Nontrivial R]
    (M : ℕ → ℝ) (hM : ANTLocal.IntRAM.WellBehaved M) (hmul : MultiplicationBound R M) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ (m k : ℕ) (g h : R[X][X]), 0 < m → 0 < k →
        g.degree < (m:WithBot ℕ) → h.degree < (m:WithBot ℕ) →
        (∀ i : ℕ, (g.coeff i).degree < (k:WithBot ℕ)) →
        (∀ i : ℕ, (h.coeff i).degree < (k:WithBot ℕ)) →
        ∃ out : FieldRAM.Output R, out.naturals=[] ∧
          out.fields=List.ofFn (fun i : Fin ((2*m-1)*(2*k-1)) ↦
            ((g*h).coeff (i.val/(2*k-1))).coeff (i.val%(2*k-1))) ∧
          OperationsWithin code
            ⟨[m,k],
              (List.ofFn fun i : Fin (m*k) ↦ (g.coeff (i.val/k)).coeff (i.val%k)) ++
              (List.ofFn fun i : Fin (m*k) ↦ (h.coeff (i.val/k)).coeff (i.val%k))⟩ out
            (C*M (k*m)) := by sorry
end ANTLocal.Ch17.Fast
