/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
@[expose] public section
open ANTLocal.Computation
namespace ANTLocal.Ch18
theorem projected_sequence_minpoly_algorithm {F : Type*} [Field F] [Fintype F] :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (ell M : ℕ) (s : ℕ → Fin ell → F), 0 < ell → 0 < M → M ≤ ell →
        sequenceMinpoly (F := F) s ≠ 0 → (sequenceMinpoly (F := F) s).natDegree ≤ M →
        LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val) →
        RandomFieldRAM.LasVegasWithin code
          ⟨[ell,M,Fintype.card F],
            (List.ofFn fun i : Fin (2*M) ↦ List.ofFn (s i.val)).flatten⟩
          (fun out ↦ out.naturals=[] ∧ out.fields=polynomialCoefficients (sequenceMinpoly (F := F) s))
          (C*M*ell) (C*M*ell) := by sorry
end ANTLocal.Ch18
