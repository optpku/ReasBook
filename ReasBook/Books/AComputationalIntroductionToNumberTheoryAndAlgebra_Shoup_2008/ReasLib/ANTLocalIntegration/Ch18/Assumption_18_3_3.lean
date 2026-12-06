/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import Mathlib.LinearAlgebra.Dual.Defs
@[expose] public section
namespace ANTLocal.Ch18
theorem degree_zero_minpoly_case {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (s : ℕ → V) (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hdegree : (sequenceMinpoly (F := F) s).natDegree=0) :
    sequenceMinpoly (F := F) s=1 ∧ s=0 ∧
      ∀ pi : Module.Dual F V, sequenceMinpoly (F := F) (fun i ↦ pi (s i))=1 := by sorry
end ANTLocal.Ch18
