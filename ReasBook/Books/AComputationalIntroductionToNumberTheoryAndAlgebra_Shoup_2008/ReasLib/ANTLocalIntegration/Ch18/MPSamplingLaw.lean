/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPReachable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_1

@[expose] public section

open Polynomial

namespace ANTLocal.Ch18.MPProcess

/-- A uniform draw of the coordinate vector of a functional induces a uniform
draw of the coefficients of its projected numerator. The projected minimal
polynomial for that same draw is the actual quotient used by Algorithm MP. -/
theorem numerator_sampler {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    ∃ T : (Fin ell → F) →ₗ[F] (Fin (sequenceMinpoly (F := F) s).natDegree → F),
      Function.Surjective T ∧ (PMF.uniformOfFintype (Fin ell → F)).map T = PMF.uniformOfFintype _ ∧
      ∀ π : Fin ell → F, sequenceMinpoly (F := F) (fun n ↦ ∑ j, π j * s n j) =
        projectedFactor (sequenceMinpoly (F := F) s) (boundedPolynomial (T π)) := by
  rename_i df
  cases (Subsingleton.elim (Classical.decEq F) df)
  classical
  let φ := sequenceMinpoly (F := F) s
  let m := φ.natDegree
  let L : (Fin ell → F) ≃ₗ[F] Module.Dual F (Fin ell → F) := (Pi.basisFun F (Fin ell)).constr F
  have hL (π v : Fin ell → F) : (L π) v = ∑ j, π j*v j := by
    simp [L,Module.Basis.constr_apply_fintype,mul_comm]
  obtain ⟨σ, hσ, hcomp⟩ := surjective_projection_formula s hphi hfull
  let e := degreeLTEquiv F m
  let T := e.toLinearMap.comp (σ.comp L.toLinearMap)
  have hT : Function.Surjective T := e.surjective.comp (hσ.comp L.surjective)
  refine ⟨T, hT, uniform_surjective_linear_image ell m T hT, ?_⟩
  intro π
  have eπ : boundedPolynomial (T π) = (σ (L π)).val := by
    change ((e.symm (e (σ (L π)))).val) = _
    rw [e.symm_apply_apply]
  rw [eπ]
  unfold projectedFactor
  have hh := hcomp (L π)
  simp only [hL] at hh
  exact hh

/-- The actual active PMF has the same distribution as applying Algorithm MP
to an independent uniform vector of numerator coefficients. -/
theorem active_numerator_law {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (g : F[X]) :
    step s ⟨g,false⟩ = (PMF.uniformOfFintype (Fin (sequenceMinpoly (F := F) s).natDegree → F)).map
      (fun a ↦
        let g' := normalizedLCM g (projectedFactor (sequenceMinpoly (F := F) s) (boundedPolynomial a))
        ⟨g', decide (firstCombination s g' = 0)⟩) := by
  classical
  obtain ⟨T, _, hT, hpoly⟩ := numerator_sampler s hphi hfull
  rw [← hT,PMF.map_comp]
  unfold step
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext π
  rw [hpoly]
  rfl

end ANTLocal.Ch18.MPProcess
