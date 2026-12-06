/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
@[expose] public section
open ANTLocal.Computation Polynomial
namespace ANTLocal.Ch18.Exercise_18_3_3
theorem vector_combination_cost {F : Type*} [Field F] :
    ∃ (combine : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (ell M : ℕ) (s : Fin (M+1) → Fin ell → F) (c : Fin (M+1) → F),
        0 < ell → 0 < M → ∃ out : FieldRAM.Output F, out.naturals=[] ∧
          out.fields=List.ofFn (fun j ↦ ∑ i, c i*s i j) ∧
          FieldRAM.ComputesWithWorkspace combine
            ⟨[ell,M],List.ofFn c ++ (List.ofFn fun i ↦ List.ofFn (s i)).flatten⟩ out
            (C*M*ell) (C*M*ell) := by sorry
theorem first_combination_tests_recurrence {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (s : ℕ → V) (g : F[X])
    (hmin : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (hdegree : g.natDegree ≤ (sequenceMinpoly (F := F) s).natDegree) :
    (∑ i ∈ Finset.range (g.natDegree+1), g.coeff i • s i)=0 ↔ generates g s := by sorry
end ANTLocal.Ch18.Exercise_18_3_3
