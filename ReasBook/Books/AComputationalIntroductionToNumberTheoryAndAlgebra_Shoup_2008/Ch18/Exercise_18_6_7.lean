/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_6_6
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
structure PrimaryFactors (F V : Type*) [Field F] [AddCommGroup V] [Module F[X] V] where
  count : ℕ
  factor : Fin count → F[X]
  exponent : Fin count → ℕ
  monic : ∀ i, (factor i).Monic
  irreducible : ∀ i, Irreducible (factor i)
  exponent_pos : ∀ i, 0 < exponent i
  equiv : V ≃ₗ[F[X]]
    (∀ i : Fin count, F[X] ⧸ Ideal.span ({factor i^exponent i} : Set F[X]))
theorem primary_decomposition_and_form {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V] [FiniteDimensional F V]
    (hV : 0 < Module.finrank F V) :
    (∃ d : PrimaryFactors F V,
      ∃ b : Module.Basis (Σ i : Fin d.count, Fin (d.factor i^d.exponent i).natDegree) F V,
        (LinearMap.toMatrix b b (xAction (F := F) (V := V))).transpose=
          companionBlocks (fun i ↦ d.factor i^d.exponent i)) ∧
    ∀ d e : PrimaryFactors F V,
      (List.ofFn fun i ↦ d.factor i^d.exponent i).Perm
        (List.ofFn fun i ↦ e.factor i^e.exponent i) := by sorry
end ANTLocal.Ch18
