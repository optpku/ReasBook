/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
noncomputable def listDraw {F : Type*} [Field F] [DecidableEq F]
    (H samples : List F[X]) (h : F[X]) : F[X] := samples[H.idxOf h]?.getD 0
theorem edf_one_iteration_cost :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∀ (w k : ℕ) (H samples : List F[X]), 0 < w → 0 < k →
          Fintype.card F=2^w → H.Nodup → H.Pairwise IsCoprime → samples.length=H.length →
          (∀ h ∈ H, h.Monic ∧ Squarefree h ∧ 0 < h.natDegree) →
          (∀ i : Fin H.length, (samples[i.val]?.getD 0).degree < (H.get i).degree) →
          ∃ (out : FieldRAM.Output F) (result : List F[X]), result.Nodup ∧
            factorizationOutput out (result.map (fun h ↦ (h,1))) ∧
            result.toFinset=edfIteration w k H.toFinset (listDraw H samples) ∧
            FieldRAM.ComputesWithWorkspace code
              (polynomialInput [w,k,H.length] (H++samples)) out
              (C*k*Nat.size (Fintype.card F)*(H.map (fun h ↦ h.natDegree^2)).sum)
              (C*((H.map Polynomial.natDegree).sum+1)^2) := by sorry
theorem iteration_degree_budget {F : Type*} [Field F] (H : List F[X]) :
    (H.map (fun h ↦ h.natDegree^2)).sum ≤ ((H.map Polynomial.natDegree).sum)^2 := by sorry
end ANTLocal.Ch20
