/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_7
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
@[expose] public section
namespace ANTLocal.Ch18
theorem exists_independent_krylov_family {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (h : minpoly F t ≠ 0) :
    ∃ v : V, LinearIndependent F
      (fun i : Fin (minpoly F t).natDegree ↦ (t ^ i.val) v) := by sorry
end ANTLocal.Ch18
