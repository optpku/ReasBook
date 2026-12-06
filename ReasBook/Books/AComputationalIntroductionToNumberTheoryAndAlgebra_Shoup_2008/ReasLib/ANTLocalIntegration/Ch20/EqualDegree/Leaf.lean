/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SplitDrift

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine

open Polynomial
open scoped ENNReal

/-- A deterministic leaf consumes its potential when it leaves the active
suffix. Cost and potential use the same per-square charge scale as split rounds. -/
theorem leaf_cost_potential_drift {F : Type*} [Field F] (g : F[X]) (tail : List F[X])
    (before after scale : ℝ≥0∞)
    (bound : after ≤ before+scale*(g.natDegree : ℝ≥0∞)^2) :
    after+4*scale*(potential tail : ℝ≥0∞) ≤
      before+4*scale*(potential (g::tail) : ℝ≥0∞) := by
  have start : (potential (g::tail) : ℝ≥0∞) =
      (g.natDegree : ℝ≥0∞)^2+(potential tail : ℝ≥0∞) := by
    change ((g.natDegree^2+potential tail : ℕ) : ℝ≥0∞) = _
    norm_cast
  have h4 : scale ≤ 4*scale := by
    simpa using mul_le_mul_right' (show (1 : ℝ≥0∞) ≤ 4 by norm_num) scale
  rw [start,mul_add,←add_assoc]
  gcongr
  apply bound.trans
  gcongr

/-- An active agenda slot cannot have degree below the common factor degree. -/
theorem FactorAgenda.current_degree_ge {F : Type*} [Field F]
    {k : ℕ} {f g : F[X]} {done tail : List F[X]} (h : FactorAgenda f k done (g::tail))
    (sf : Squarefree f) (each : ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree=k) :
    k ≤ g.natDegree := by
  have hg : g ∈ done++g::tail := by simp
  have dvd := h.dvd hg
  have mon := (h.positive g hg).1
  have pos := (h.positive g hg).2
  obtain ⟨_, blocks, _, _, _, _, degree⟩ :=
    ANTLocal.Ch20.EqualDegreeOutput.encoded_equal_degree_factors g k mon
      (sf.squarefree_of_dvd dvd) (fun p pIrr pDiv => each p pIrr (pDiv.trans dvd))
  have one : 1 ≤ blocks.length := by
    by_contra h0
    have len : blocks.length=0 := by omega
    rw [len,mul_zero] at degree
    omega
  have lower := Nat.mul_le_mul_left k one
  rw [mul_one,degree] at lower
  exact lower

end ANTLocal.Ch20.EDFMachine
end
