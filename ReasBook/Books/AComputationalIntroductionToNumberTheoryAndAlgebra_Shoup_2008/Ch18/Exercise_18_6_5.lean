/-
Authors: Yankun Wang
-/

module
public import Mathlib.Tactic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_6_7
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
structure InvariantFactors (F V : Type*) [Field F] [AddCommGroup V] [Module F[X] V] where
  count : ℕ
  count_pos : 0 < count
  factor : Fin count → F[X]
  monic : ∀ i, (factor i).Monic
  positive_degree : ∀ i, 0 < (factor i).natDegree
  chain : ∀ i j : Fin count, i.val+1=j.val → factor i ∣ factor j
  equiv : V ≃ₗ[F[X]] (∀ i : Fin count, F[X] ⧸ Ideal.span ({factor i} : Set F[X]))
theorem invariant_factor_decomposition {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V]
    [FiniteDimensional F V] (hV : 0 < Module.finrank F V)
    (phi : F[X]) (hphi : phi.Monic)
    (hann : Module.annihilator F[X] V=Ideal.span ({phi} : Set F[X])) :
    (∃ d : InvariantFactors F V, d.factor ⟨d.count-1,by have h := d.count_pos; omega⟩=phi) ∧
      ∀ d e : InvariantFactors F V, ∃ h : d.count=e.count,
        ∀ i : Fin d.count, d.factor i=e.factor (Fin.cast h i) := by sorry
theorem module_exponent_degree_bounds {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V] [FiniteDimensional F V]
    (hV : 0 < Module.finrank F V) (phi : F[X]) (hphi : phi.Monic)
    (hann : Module.annihilator F[X] V = Ideal.span ({phi} : Set F[X])) :
    1 ≤ phi.natDegree ∧ phi.natDegree ≤ Module.finrank F V :=
  sorry

end ANTLocal.Ch18
