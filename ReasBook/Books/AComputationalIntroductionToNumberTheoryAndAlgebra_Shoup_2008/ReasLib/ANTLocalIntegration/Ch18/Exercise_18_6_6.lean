/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_6_5
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section
open Polynomial Matrix
namespace ANTLocal.Ch18
noncomputable def rowCompanion {F : Type*} [Field F] (p : F[X]) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) F :=
  fun i j ↦ if i.val+1=p.natDegree then -p.coeff j.val else if i.val+1=j.val then 1 else 0
noncomputable def companionBlocks {F : Type*} [Field F] {t : ℕ} (p : Fin t → F[X]) :
    Matrix (Σ i : Fin t, Fin (p i).natDegree) (Σ i : Fin t, Fin (p i).natDegree) F :=
  Matrix.blockDiagonal' fun i ↦ rowCompanion (p i)
theorem decomposition_intertwines_x {F V : Type*} [Field F] [AddCommGroup V]
    [Module F[X] V] (d : InvariantFactors F V) (v : V) :
    d.equiv ((X : F[X]) • v) = (X : F[X]) • d.equiv v := by sorry
/-- The book acts on row vectors. Mathlib's toMatrix acts on columns, so transpose
is explicit in the source-facing companion matrix identity. -/
theorem rational_canonical_form {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V] (d : InvariantFactors F V) :
    ∃ b : Module.Basis (Σ i : Fin d.count, Fin (d.factor i).natDegree) F V,
      (LinearMap.toMatrix b b (xAction (F := F) (V := V))).transpose=companionBlocks d.factor := by sorry
end ANTLocal.Ch18
