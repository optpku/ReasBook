/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_6_6
@[expose] public section
namespace ANTLocal.Ch18.Example_18_6_1
theorem displayed_companion_blocks {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module (Polynomial F) V] [IsScalarTower F (Polynomial F) V]
    (d : ANTLocal.Ch18.InvariantFactors F V) :
    ∃ b : Module.Basis (Σ i : Fin d.count, Fin (d.factor i).natDegree) F V,
      (LinearMap.toMatrix b b (ANTLocal.Ch18.xAction (F := F) (V := V))).transpose=
        ANTLocal.Ch18.companionBlocks d.factor := by sorry
end ANTLocal.Ch18.Example_18_6_1
