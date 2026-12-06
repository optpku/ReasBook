/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_3_3
public import Mathlib.LinearAlgebra.Dual.Defs
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
noncomputable def vectorLcmProbability {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ell : ℕ} (t : Module.End F (Fin ell → F)) (s : ℕ) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin s → Fin ell → F ↦
    (List.ofFn fun j ↦ vectorMinpoly t (a j)).foldl normalizedLCM 1=minpoly F t)).card:ℚ) /
      (Fintype.card F)^(ell*s)
noncomputable def projectedVectorLcmProbability {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ell : ℕ} (t : Module.End F (Fin ell → F)) (pi : Module.Dual F (Fin ell → F)) (s : ℕ) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin s → Fin ell → F ↦
    (List.ofFn fun j ↦ sequenceMinpoly (F := F) (fun i ↦ pi ((t^i) (a j)))).foldl
      normalizedLCM 1=minpoly F t)).card:ℚ)/(Fintype.card F)^(ell*s)
theorem random_vectors_capture_operator_minpoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ell s : ℕ) (hell : 0 < ell) (t : Module.End F (Fin ell → F)) :
    ((minpoly F t).natDegree=ell → vectorLcmProbability t s=lambdaPhi (minpoly F t) s) ∧
    (∃ pi : Module.Dual F (Fin ell → F),
      sequenceMinpoly (F := F) (fun i ↦ pi.comp (t^i))=minpoly F t ∧
        projectedVectorLcmProbability t pi s=lambdaPhi (minpoly F t) s ∧
        ∀ a : Fin ell → F,
          sequenceMinpoly (F := F) (fun i ↦ pi ((t^i) a)) ∣ vectorMinpoly t a) ∧
    lambdaPhi (minpoly F t) s ≤ vectorLcmProbability t s := by sorry
end ANTLocal.Ch18
