/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_8
public import Mathlib.RingTheory.AdjoinRoot

/-! Example 14.4.2 (book Example 14.1): the row companion matrix represents
multiplication by the class of X in the power basis of R[X]/(f). -/
@[expose] public section
namespace ANTLocal.Ch14
universe u
variable {R : Type u} [CommRing R]
open scoped BigOperators

theorem companion_represents_root_multiplication (f : Polynomial R)
    (u : Rˣ) (hu : f.leadingCoeff = (u : R)) (hd : 0 < f.natDegree) :
    ∃ b : Module.Basis (Fin f.natDegree) R (AdjoinRoot f),
      (∀ i, b i = (AdjoinRoot.root f) ^ (i : ℕ)) ∧
      ∀ i, AdjoinRoot.root f * b i =
        ∑ j, companionRowMatrix f u i j • b j := by
  sorry
end ANTLocal.Ch14
