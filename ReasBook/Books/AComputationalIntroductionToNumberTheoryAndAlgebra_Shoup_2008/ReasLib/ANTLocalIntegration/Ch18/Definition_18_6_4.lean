/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic
public import Mathlib.LinearAlgebra.AnnihilatingPolynomial
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.PrincipalIdealDomain
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
noncomputable def vectorAnnihilator {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) : Ideal F[X] where
  carrier := {p | (aeval t p) v = 0}
  zero_mem' := by
    simp
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_setOf_eq] at hp hq ⊢
    rw [map_add, LinearMap.add_apply, hp, hq, add_zero]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    rw [smul_eq_mul, map_mul, Module.End.mul_apply, hp, map_zero]
noncomputable def vectorMinpoly {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) : F[X] :=
  let p := Submodule.IsPrincipal.generator (vectorAnnihilator t v)
  p * Polynomial.C p.leadingCoeff⁻¹
theorem vectorMinpoly_spec {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) :
    ((vectorMinpoly t v).Monic ∨ vectorMinpoly t v = 0) ∧
      (∀ p : F[X], (aeval t p) v = 0 ↔ vectorMinpoly t v ∣ p) ∧
      ∀ p : F[X], (p.Monic ∨ p = 0) →
        (∀ q : F[X], (aeval t q) v = 0 ↔ p ∣ q) → p = vectorMinpoly t v := by sorry
/-- The polynomial-linear map whose kernel defines the vector's minimal polynomial. -/
noncomputable def vectorOrbitMap {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) : F[X] →ₗ[F[X]] Module.AEval F V t where
  toFun p := p • Module.AEval.of F V t v
  map_add' p q := add_smul p q _
  map_smul' p q := mul_smul p q _

theorem vectorOrbitMap_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) (p : F[X]) :
    vectorOrbitMap t v p = Module.AEval.of F V t ((aeval t p) v) :=
  rfl

theorem vectorOrbitMap_ker {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (v : V) :
    (vectorOrbitMap t v).ker = (vectorAnnihilator t v : Submodule F[X] F[X]) := by
  ext p
  change vectorOrbitMap t v p = 0 ↔ (aeval t p) v = 0
  rw [vectorOrbitMap_apply]
  rfl

theorem vectorAnnihilator_eq_annIdealUnder {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (t : Module.End F V) (v : V) :
    vectorAnnihilator t v = AnnihilatingPolynomial.annIdealUnder t v := by
  ext p
  rw [AnnihilatingPolynomial.mem_annIdealUnder]
  rfl

theorem vectorMinpoly_eq_minimalPolyUnder {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (t : Module.End F V) (v : V) :
    vectorMinpoly t v = AnnihilatingPolynomial.minimalPolyUnder t v := by
  let normalizedGenerator (I : Ideal F[X]) : F[X] :=
    let g := Submodule.IsPrincipal.generator I
    g * C g.leadingCoeff⁻¹
  exact congrArg normalizedGenerator (vectorAnnihilator_eq_annIdealUnder t v)

end ANTLocal.Ch18
