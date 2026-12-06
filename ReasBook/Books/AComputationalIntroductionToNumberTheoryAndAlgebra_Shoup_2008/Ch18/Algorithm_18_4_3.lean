/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Algorithm_18_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Algorithm_18_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_4
@[expose] public section
namespace ANTLocal.Ch18
theorem sparse_linear_solution_algorithms {F : Type*} [Field F] [Fintype F] :
    ∃ (solve kernel : LinearOracle.Program) (C : ℕ), 0 < C ∧
      ∀ (ell : ℕ) (t : Module.End F (Fin ell → F)), 0 < ell →
        (Function.Bijective t → ∀ delta : Fin ell → F,
          LinearOracle.LasVegasWithin t solve ⟨[ell],List.ofFn delta⟩
            (fun out ↦ ∃ gamma : Fin ell → F, out.naturals=[] ∧
              out.fields=List.ofFn gamma ∧ t gamma=delta ∧
              ∀ other : Fin ell → F, t other=delta → other=gamma)
            (C*ell^2) (C*ell) (C*ell)) ∧
        (¬ Function.Bijective t →
          LinearOracle.LasVegasWithin t kernel ⟨[ell],[]⟩
            (fun out ↦ ∃ gamma : Fin ell → F, out.naturals=[] ∧
              out.fields=List.ofFn gamma ∧ gamma ≠ 0 ∧ t gamma=0)
            (C*ell^2) (C*ell) (C*ell)) := by sorry

/-- The stored prefix in the warehouse strategy occupies 2ℓ vectors. -/
def warehouseOrbitPrefix {F : Type*} [Field F] {ell : ℕ}
    (τ : Module.End F (Fin ell → F)) (β : Fin ell → F) : List F :=
  (List.ofFn fun i : Fin (2 * ell) => List.ofFn ((τ ^ i.val) β)).flatten

theorem warehouseOrbitPrefix_size {F : Type*} [Field F] {ell : ℕ}
    (τ : Module.End F (Fin ell → F)) (β : Fin ell → F) :
    (warehouseOrbitPrefix τ β).length = 2 * ell^2 := by sorry

/-- The just-in-time tail uses the Horner fold on divX φ. The coefficient
    factor in the bijective case is applied after computing this tail. -/
theorem sparse_solver_tail_horner {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (τ : Module.End F V) (β : V) (φ : Polynomial F) :
    GeneratingPolynomial.hornerScheme τ β φ.divX =
      ∑ j ∈ Finset.range φ.natDegree, φ.coeff (j+1) • (τ ^ j) β := by sorry

alias sparse_solver_just_in_time_cost := polynomial_orbit_evaluation_strategies

end ANTLocal.Ch18
