/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_2
@[expose] public section
namespace ANTLocal.Ch16.Distinguished
/-- A system of one actual irreducible in each associate class. The source's
word natural is editorial; no undefined naturality predicate is asserted. -/
abbrev System (D : Type*) [CommRing D] [IsDomain D] :=
  {S : Set D // RepresentsIrreducibles S}
theorem system_bridge {D : Type*} [CommRing D] [IsDomain D] (S : System D) :
    (∀ p ∈ S.val, Irreducible p) ∧
      ∀ p : D, Irreducible p → ∃! q : D, q ∈ S.val ∧ Associated q p := S.property
theorem exists_system (D : Type*) [CommRing D] [IsDomain D] : Nonempty (System D) := by sorry
end ANTLocal.Ch16.Distinguished
