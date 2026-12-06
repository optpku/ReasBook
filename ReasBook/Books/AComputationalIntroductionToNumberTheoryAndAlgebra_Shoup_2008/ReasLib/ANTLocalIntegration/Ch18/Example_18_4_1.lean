/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
namespace ANTLocal.Ch18
theorem linear_orbit_sequence_full_rank {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (t : Module.End F V) (b : V) :
    sequenceMinpoly (F := F) (fun i ↦ (t^i) b)=vectorMinpoly t b ∧
      vectorMinpoly t b ≠ 0 ∧
      LinearIndependent F (fun i : Fin (vectorMinpoly t b).natDegree ↦ (t^i.val) b) := by sorry
end ANTLocal.Ch18
