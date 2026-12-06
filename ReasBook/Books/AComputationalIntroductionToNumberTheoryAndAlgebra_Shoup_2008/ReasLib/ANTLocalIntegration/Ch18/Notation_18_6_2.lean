/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
noncomputable def cyclicSpace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) : Submodule F V :=
  Submodule.span F (Set.range fun p : F[X] ↦ (aeval t p) v)
/-- The cyclic space is the actual polynomial orbit, already closed under addition and scaling. -/
theorem mem_cyclicSpace_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v x : V) :
    x ∈ cyclicSpace t v ↔ ∃ p : F[X], (aeval t p) v = x :=
  sorry

theorem vectorOrbitMap_range {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) :
    (vectorOrbitMap t v).range = Submodule.span F[X]
      ({Module.AEval.of F V t v} : Set (Module.AEval F V t)) :=
  sorry

theorem cyclic_space_basis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) (h : vectorMinpoly t v ≠ 0) :
    ∃ b : Module.Basis (Fin (vectorMinpoly t v).natDegree) F (cyclicSpace t v),
      (∀ i, ((b i : cyclicSpace t v) : V) = (t ^ i.val) v) ∧
      Module.finrank F (cyclicSpace t v) = (vectorMinpoly t v).natDegree ∧
      ¬ LinearIndependent F (fun i : Fin ((vectorMinpoly t v).natDegree+1) ↦ (t ^ i.val) v) ∧
      ∀ k : ℕ, ¬ LinearIndependent F (fun i : Fin (k+1) ↦ (t ^ i.val) v) →
        (vectorMinpoly t v).natDegree ≤ k := by sorry
theorem cyclic_polynomial_module_quotient {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (t : Module.End F V) (v : V) :
    Nonempty ((Submodule.span F[X]
      ({Module.AEval.of F V t v} : Set (Module.AEval F V t))) ≃ₗ[F[X]]
      (F[X] ⧸ Ideal.span ({vectorMinpoly t v} : Set F[X]))) := by sorry

/-- The quotient equivalence sends each class to the corresponding point of the orbit. -/
theorem cyclic_polynomial_module_quotient_apply {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (t : Module.End F V) (v : V) :
    ∃ e : (F[X] ⧸ Ideal.span ({vectorMinpoly t v} : Set F[X])) ≃ₗ[F[X]]
      (vectorOrbitMap t v).range,
      ∀ p : F[X], (e (Ideal.Quotient.mk (Ideal.span ({vectorMinpoly t v} : Set F[X])) p) :
        Module.AEval F V t) = vectorOrbitMap t v p :=
  sorry

end ANTLocal.Ch18
