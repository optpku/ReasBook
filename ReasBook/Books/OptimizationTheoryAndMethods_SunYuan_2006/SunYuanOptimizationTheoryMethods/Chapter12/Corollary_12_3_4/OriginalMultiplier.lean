/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Corollary_12_3_4

/-! # Equality-constrained SQP need not have little-o multiplier errors

The unique feasible linearized step is `-x`. It reaches the exact solution, but
its multiplier has exactly the size of the current iterate error. -/

noncomputable section

open Filter Topology Asymptotics

namespace SunYuan.SqpMultiplier

local notation "E" => EuclideanSpace ℝ (Fin 1)

def prob : StandardPenaltyProblem 1 1 := ⟨1, le_rfl, fun _ => 0, fun _ x => x 0⟩

lemma active (i : Fin 1) : i ∈ prob.activeConstraintSet 0 :=
  (prob.mem_activeConstraintSet_iff_eq_or_mem_activeIneqIndexSet _ _).mpr (.inl i.isLt)

lemma grad (i : Fin 1) (x : E) :
    gradient (prob.constraint i) x = EuclideanSpace.single 0 1 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have eq : InnerProductSpace.toDual ℝ E (EuclideanSpace.single (0 : Fin 1) 1) =
      EuclideanSpace.proj 0 := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [eq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

lemma jac (x : E) :
    prob.activeConstraintJacobian x 0 = ContinuousLinearMap.id ℝ E := by
  ext v i
  fin_cases i
  simp [StandardPenaltyProblem.activeConstraintJacobian, active, grad,
    ContinuousLinearMap.smulRight_apply]

lemma val (x : E) : prob.activeConstraintValues x 0 = x := by
  ext i
  fin_cases i
  simp [StandardPenaltyProblem.activeConstraintValues, active]
  rfl

def seq (k : ℕ) : E := (1 / ((k : ℝ) + 1)) • EuclideanSpace.single 0 (1 : ℝ)

lemma unit_ne : (EuclideanSpace.single 0 1 : E) ≠ 0 := by
  intro he
  have hh := congrArg (fun z => z 0) he
  simp at hh

lemma seq_ne (k : ℕ) : seq k ≠ 0 :=
  smul_ne_zero (by positivity : (1 / ((k : ℝ) + 1)) ≠ 0) unit_ne

def data : HasSqpSuperlinearConvergenceAssumptions prob seq where
  activeSet := fun _ => prob.activeIneqIndexSet 0
  xStar := 0
  lamStar := 0
  objective_contDiff := contDiff_const
  constraint_contDiff := fun _ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  tendsto_xSeq := by
    unfold seq
    simpa only [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := (EuclideanSpace.single 0 1 : E)))
  isSqpLagrangeMultiplier := by
    refine ⟨fun _ _ => rfl, fun i h => (not_le.mpr i.isLt h).elim,
      fun i h => (not_le.mpr i.isLt h).elim, ?_, fun i h => (not_le.mpr i.isLt h).elim⟩
    have h : (fun x => prob.lagrangian x 0) = fun _ => (0 : ℝ) := by
      funext x
      simp [StandardPenaltyProblem.lagrangian, ConstrainedOptimizationProblem.lagrangian]
      rfl
    rw [h]
    exact (hasGradientAt_const _ _).gradient
  activeConstraint_linearIndependent := by
    apply LinearIndependent.linearIndepOn
    rw [linearIndependent_unique_iff, grad]
    exact unit_ne
  lagrangianHessianQuadratic_nondegenerate := by
    intro d hne h
    exfalso
    apply hne
    have hz := h 0 (active 0)
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) 0 d.ofLp = 0 at hz
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.fderiv] at hz
    ext i
    fin_cases i
    exact hz
  activeSet_eventually_eq := Eventually.of_forall fun _ => rfl

def activePart
    (problem : StandardPenaltyProblem 1 1)
    (xStar μ : E) : E :=
  let _ : DecidablePred (fun i : Fin 1 ↦ i ∈ problem.activeConstraintSet xStar) :=
    Classical.decPred _
  ∑ i : Fin 1,
    EuclideanSpace.single i (if i ∈ problem.activeConstraintSet xStar then μ i else 0)

lemma full (v : E) : activePart prob 0 v = v := by
  ext i
  fin_cases i
  simp [activePart, active]

/-- The original auxiliary specialized to a single equality in one dimension. -/
def Claim : Prop :=
  ∀ (problem : StandardPenaltyProblem 1 1)
    (x d : ℕ → E)
    (B : ℕ → E →L[ℝ] E)
    (lam : ℕ → E)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (_hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (_hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (_hLam :
      ∀ᶠ k in atTop,
        gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
            B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k - h1231.lamStar)),
    (fun k ↦ ‖activePart problem h1231.xStar (lam k - h1231.lamStar)‖) =o[atTop]
      fun k ↦ ‖x k - h1231.xStar‖

theorem not_activePartNorm_isLittleO_iterateError_of_stackedActualSqpPairLocal : ¬ Claim := by
  intro hh
  have ht := hh prob seq (fun k => -seq k) (fun _ => ContinuousLinearMap.id ℝ E)
    (fun k => -seq k) data (Eventually.of_forall fun _ => ContinuousLinearMap.adjoint_id) (by
      refine ⟨0, fun k _ => ?_⟩
      change isSqpSubproblemSolution _ _ (prob.activeConstraintJacobian (seq k) 0)
        (prob.activeConstraintValues (seq k) 0) (-seq k)
      rw [jac, val]
      simp only [isSqpSubproblemSolution, satisfiesSqpLinearizedConstraints,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      exact ⟨trivial, by
        rintro v rfl
        exact le_rfl⟩) (by
      refine Eventually.of_forall fun k => ?_
      have hg : gradient prob.objective (seq k) = 0 := (hasGradientAt_const _ _).gradient
      simp [data, hg, jac])
  obtain ⟨k, hk⟩ := (ht.def (show (0:ℝ) < 1/2 by norm_num)).exists
  simp [data, full] at hk
  linarith [norm_pos_iff.mpr (seq_ne k)]

end SunYuan.SqpMultiplier
