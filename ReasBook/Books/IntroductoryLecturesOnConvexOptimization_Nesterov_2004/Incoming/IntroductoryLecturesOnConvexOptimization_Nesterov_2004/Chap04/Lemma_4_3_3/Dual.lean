/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_3_1.Primal
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Lemma_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_3_3

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open LinearMap (BilinForm)
open LinearMap.BilinForm
open scoped PrimalHilbert BInducedNorm CubicNewtonStepNotation Gradient

universe u

/-- Helper for Lemma 4.3.3: for real continuous linear functionals, the support function of the
ambient closed unit ball equals the operator norm. -/
private theorem ContinuousLinearMap.sSup_unitClosedBall_eq_norm_real
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : F →L[ℝ] ℝ) :
    sSup (g '' Metric.closedBall (0 : F) 1) = ‖g‖ := by
  let S : Set ℝ := g '' Metric.closedBall (0 : F) 1
  let T : Set ℝ := (fun x : F ↦ |g x|) '' Metric.closedBall (0 : F) 1
  have hS_nonempty : S.Nonempty := ⟨0, ⟨0, by simp, by simp⟩⟩
  have hS_bound : ∀ y ∈ S, y ≤ ‖g‖ := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hgx : |g x| ≤ ‖g‖ * ‖x‖ := by
      simpa [Real.norm_eq_abs] using g.le_opNorm x
    -- Bound each evaluation on the closed unit ball by the operator norm.
    calc
      g x ≤ |g x| := le_abs_self _
      _ ≤ ‖g‖ * ‖x‖ := hgx
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
      _ = ‖g‖ := by ring
  have hS_bdd : BddAbove S := ⟨‖g‖, hS_bound⟩
  have hT_nonempty : T.Nonempty := ⟨0, ⟨0, by simp, by simp⟩⟩
  have hT_subset : T ⊆ S := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    by_cases hgx : 0 ≤ g x
    · exact ⟨x, hx, by simp [abs_of_nonneg hgx]⟩
    · refine ⟨-x, by simpa [Metric.mem_closedBall, dist_eq_norm] using hx, ?_⟩
      simp [abs_of_neg (lt_of_not_ge hgx)]
  have hsSup_T_le : sSup T ≤ sSup S := by
    refine csSup_le hT_nonempty ?_
    intro y hy
    exact le_csSup hS_bdd (hT_subset hy)
  have hT_eq : sSup T = ‖g‖ := by
    simpa [T, Real.norm_eq_abs] using ContinuousLinearMap.sSup_unitClosedBall_eq_norm g
  have hsSup_S_le : sSup S ≤ ‖g‖ := csSup_le hS_nonempty hS_bound
  have hnorm_le : ‖g‖ ≤ sSup S := by
    rw [← hT_eq]
    exact hsSup_T_le
  -- The absolute-value support formula and symmetry of the ball recover the usual support value.
  exact le_antisymm hsSup_S_le hnorm_le

/-- Helper for Lemma 4.3.3: on the intrinsic carrier `PrimalSpace B`, the generic operator norm
on the continuous dual agrees with the chapter's `B`-dual norm. -/
lemma LinearMap.BilinForm.strongDualNorm_eq_bDualNormOnPrimalSpace
    {F : Type u} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (B : BilinForm ℝ F) [Fact B.toQuadraticMap.PosDef]
    (g : PrimalSpace B →L[ℝ] ℝ) :
    ‖g‖ = ‖(g).toLinearMap‖[B,*] := by
  have hball :
      {x : PrimalSpace B | B.primalSeminorm Fact.out x ≤ 1} =
        Metric.closedBall (0 : PrimalSpace B) 1 := by
    ext x
    constructor
    · intro hx
      -- On `PrimalSpace B`, the ambient closed unit ball is cut out by the same norm inequality.
      change B.primalSeminorm Fact.out x ≤ 1 at hx
      have hx' : ‖x‖ ≤ 1 := by
        change B.primalSeminorm Fact.out x ≤ 1
        exact hx
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx'
    · intro hx
      -- Route correction: rewrite the closed-ball condition to an ambient norm inequality first.
      have hx' : ‖x‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      change B.primalSeminorm Fact.out x ≤ 1 at hx'
      change B.primalSeminorm Fact.out x ≤ 1
      exact hx'
  -- Rewrite the source dual norm onto the ambient closed unit ball and use the real support
  -- formula for continuous linear functionals.
  rw [B.dualNorm_eq_sSup_primalUnitBall Fact.out g.toLinearMap]
  change ‖g‖ = sSup ((fun x : PrimalSpace B => g x) '' {x | B.primalSeminorm Fact.out x ≤ 1})
  rw [hball]
  symm
  exact ContinuousLinearMap.sSup_unitClosedBall_eq_norm_real g

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section

variable {B : BilinForm ℝ E} {Mf : NNReal} {f : PrimalSpace B → ℝ}
variable [Fact B.toQuadraticMap.PosDef]

attribute [local instance]
  LinearMap.BilinForm.instNormedAddCommGroupPrimalSpaceOfFactPosDefRealToQuadraticMap
attribute [local instance] LinearMap.BilinForm.instNormedSpaceRealPrimalSpace

/-- Helper for Lemma 4.3.3: this local alias fixes the `C22` owner surface to the chapter's
`B`-induced normed structure on `PrimalSpace B`, so later helper statements do not drift onto the
inherited Hilbert-space spelling. -/
private abbrev primalSpaceMemC22
    (Mf : NNReal) (f : PrimalSpace B → ℝ) : Prop :=
  f ∈ C22[Mf]

omit [FiniteDimensional ℝ E] in
/-- Helper for Lemma 4.3.3: the symmetric associated bilinear form carries the same positive
quadratic data as `B`, so the Chapter 4.3 geometry can be transferred to the symmetric surface
used by Proposition 4.3.3. -/
lemma associated_posDef :
    (B.toQuadraticMap.associated).toQuadraticMap.PosDef := by
  -- The associated form has the same diagonal quadratic form, so positivity is unchanged.
  rw [QuadraticMap.posDef_iff_nonneg]
  let hPos : B.toQuadraticMap.PosDef := Fact.out
  refine ⟨?_, ?_⟩
  · intro z
    rw [show (B.toQuadraticMap.associated).toQuadraticMap z = B.toQuadraticMap z by
      simpa using QuadraticMap.associated_eq_self_apply ℝ B.toQuadraticMap z]
    exact hPos.nonneg z
  · intro z hz
    apply hPos.anisotropic z
    rw [← show (B.toQuadraticMap.associated).toQuadraticMap z = B.toQuadraticMap z by
      simpa using QuadraticMap.associated_eq_self_apply ℝ B.toQuadraticMap z]
    exact hz

/-- Helper for Lemma 4.3.3: typeclass search can use the positive-definite quadratic data of the
associated symmetric form. -/
instance associatedPosDefFact : Fact (B.toQuadraticMap.associated).toQuadraticMap.PosDef :=
  ⟨associated_posDef⟩

/-- Helper for Lemma 4.3.3: the associated symmetric form induces the same primal norm as `B`
because both forms have the same quadratic map on diagonal values. -/
lemma associated_primal_norm_eq
    {F : Type u} [AddCommGroup F] [Module ℝ F]
    (B : BilinForm ℝ F) [Fact B.toQuadraticMap.PosDef]
    [Fact (B.toQuadraticMap.associated).toQuadraticMap.PosDef] (z : F) :
    ‖z‖[B.toQuadraticMap.associated] = ‖z‖[B] := by
  -- Rewrite both norms by their diagonal formulas and use `associated_eq_self_apply`.
  rw [LinearMap.BilinForm.primalSeminorm_apply, LinearMap.BilinForm.primalSeminorm_apply]
  simpa using
    congrArg Real.sqrt (QuadraticMap.associated_eq_self_apply ℝ B.toQuadraticMap z)

/-- Helper for Lemma 4.3.3: the dual support function is unchanged after replacing `B` by its
associated symmetric form because the primal unit ball is unchanged. -/
lemma associated_dual_norm_eq
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B : BilinForm ℝ F) [Fact B.toQuadraticMap.PosDef]
    [Fact (B.toQuadraticMap.associated).toQuadraticMap.PosDef] (g : F →L[ℝ] ℝ) :
    ‖g‖[B.toQuadraticMap.associated,*] = ‖g‖[B,*] := by
  -- Rewrite both dual norms onto the same support-function set cut out by the primal unit ball.
  rw [LinearMap.BilinForm.dualNorm_eq_sSup_primalUnitBall_strongDual,
    LinearMap.BilinForm.dualNorm_eq_sSup_primalUnitBall_strongDual]
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzA : ‖z‖[B.toQuadraticMap.associated] ≤ 1 := by
      simpa using hz
    have hzB : ‖z‖[B] ≤ 1 := by
      rwa [associated_primal_norm_eq B z] at hzA
    exact ⟨z, by
      simpa using hzB, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzB : ‖z‖[B] ≤ 1 := by
      simpa using hz
    have hzA : ‖z‖[B.toQuadraticMap.associated] ≤ 1 := by
      rwa [associated_primal_norm_eq B z]
    exact ⟨z, by
      simpa using hzA, rfl⟩

/-- Helper for Lemma 4.3.3: the cubic Newton model is unchanged after passing to the associated
form because the cubic penalty depends only on the induced norm. -/
lemma cubicNewtonModel_associated_eq
    {M : ℝ} (x T : E) :
    cubicNewtonModel B.toQuadraticMap.associated f M x T =
      cubicNewtonModel B f M x T := by
  -- Route correction: keep the source cubic model intact and only rewrite the norm surface.
  rw [cubicNewtonModel_apply, cubicNewtonModel_apply,
    associated_primal_norm_eq B (T - x)]

/-- Helper for Lemma 4.3.3: the original cubic Newton minimizer is still a minimizer for the
associated symmetric model because the two models agree pointwise. -/
lemma associated_cubicNewtonStep_isMinOn
    {M : ℝ} (step : CubicNewtonStep B f M) (x : E) :
    IsMinOn (cubicNewtonModel B.toQuadraticMap.associated f M x) Set.univ (step x) := by
  -- Transfer the minimizing property pointwise across the identical cubic model.
  intro y hy
  simpa [cubicNewtonModel_associated_eq x] using
    step.isMinOn_apply x hy

/-- Helper for Lemma 4.3.3: the given cubic Newton map can be viewed on the associated symmetric
surface without changing its values. -/
abbrev associated_cubicNewtonStep
    {M : ℝ} (step : CubicNewtonStep B f M) :
    CubicNewtonStep B.toQuadraticMap.associated f M :=
  { toFun := step
    isMinOn := associated_cubicNewtonStep_isMinOn step }

/-- Helper for Lemma 4.3.3: in finite dimension, the bilinear-form covector `A d` is used as a
continuous linear functional through the canonical linear-to-continuous bridge. -/
abbrev bilinCovector
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : BilinForm ℝ F) (d : F) : F →L[ℝ] ℝ :=
  ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] F →L[ℝ] ℝ) (A d))

/-- Helper for Lemma 4.3.3: adding the bilinear-form covector `a • A d` shifts the canonical
dual preimage by the corresponding primal vector `a • d`. -/
lemma dualPreimage_add_bilin_smul
    {A : BilinForm ℝ E} [Fact A.toQuadraticMap.PosDef]
    (g : E →L[ℝ] ℝ) (d : E) (a : ℝ) :
    A.dualPreimage Fact.out (g.toLinearMap + a • A d) =
      A.dualPreimage Fact.out g.toLinearMap + a • d := by
  -- Evaluate both candidate preimages against `A` and use injectivity of the `A.toDual` bridge.
  let hnd : A.Nondegenerate := A.nondegenerate_of_posDef Fact.out
  apply (A.toDual hnd).injective
  ext u
  simp [LinearMap.BilinForm.dualPreimage, LinearMap.BilinForm.toDual_def, map_add, map_smul]

/-- Helper for Lemma 4.3.3: for a symmetric positive-definite form, the square of the dual norm
of a covector is the self-pairing of its canonical dual preimage. -/
lemma dualNorm_sq_eq_self_pairing
    {A : BilinForm ℝ E} [Fact A.toQuadraticMap.PosDef]
    (hSymm : A.IsSymm) (g : E →L[ℝ] ℝ) :
    ‖g‖[A,*] ^ (2 : ℕ) = g (A.dualPreimage Fact.out g.toLinearMap) := by
  -- Rewrite the dual norm by the `A.dualPreimage` formula and square the resulting square root.
  let hPos : A.toQuadraticMap.PosDef := Fact.out
  have hz_nonneg : 0 ≤ g (A.dualPreimage Fact.out g.toLinearMap) := by
    simpa using hPos.nonneg (A.dualPreimage Fact.out g.toLinearMap)
  calc
    ‖g‖[A,*] ^ (2 : ℕ) =
        (Real.sqrt (g (A.dualPreimage Fact.out g.toLinearMap))) ^ (2 : ℕ) := by
          rw [LinearMap.BilinForm.dualNorm_apply_strongDual A hSymm Fact.out g]
    _ = g (A.dualPreimage Fact.out g.toLinearMap) := by
          simp [hz_nonneg]

/-- Helper for Lemma 4.3.3: on a symmetric positive-definite surface, the square of the shifted
dual norm expands quadratically in the shift coefficient. -/
lemma shiftedDualNormSq_eq
    {A : BilinForm ℝ E} [Fact A.toQuadraticMap.PosDef]
    (hSymm : A.IsSymm) (g : E →L[ℝ] ℝ) (d : E) (a : ℝ) :
    ‖g + a • bilinCovector A d‖[A,*] ^ (2 : ℕ) =
      ‖g‖[A,*] ^ (2 : ℕ) + 2 * a * g d + a ^ (2 : ℕ) * ‖d‖[A] ^ (2 : ℕ) := by
  let r : ℝ := ‖d‖[A]
  let u : E := A.dualPreimage Fact.out g.toLinearMap
  let shift : E →L[ℝ] ℝ := g + a • bilinCovector A d
  have hnorm_sq : r ^ (2 : ℕ) = A d d := by
    dsimp [r]
    rw [LinearMap.BilinForm.primalSeminorm_apply]
    have hA_nonneg : 0 ≤ (A d) d := by
      change 0 ≤ A.toQuadraticMap d
      exact QuadraticMap.PosDef.nonneg Fact.out d
    simpa [pow_two] using (Real.sq_sqrt hA_nonneg)
  have hpair_g :
      ‖g‖[A,*] ^ (2 : ℕ) = A u u := by
    simpa [u] using dualNorm_sq_eq_self_pairing hSymm g
  have hpair_shift :
      ‖shift‖[A,*] ^ (2 : ℕ) = shift (A.dualPreimage Fact.out shift.toLinearMap) := by
    exact dualNorm_sq_eq_self_pairing hSymm shift
  have hpreimage :
      A.dualPreimage Fact.out shift.toLinearMap = u + a • d := by
    simpa [u, shift] using dualPreimage_add_bilin_smul g d a
  have hud : A u d = g d := by
    simpa only [u] using! A.dualPreimage_apply Fact.out g.toLinearMap d
  have hdu : A d u = g d := by
    rw [hSymm.eq d u, hud]
  have hdd : A d d = ‖d‖[A] ^ (2 : ℕ) := by
    exact hnorm_sq.symm
  have hgu :
      g (u + a • d) = A u (u + a • d) := by
    simpa only [u] using! (A.dualPreimage_apply Fact.out g.toLinearMap (u + a • d)).symm
  calc
    ‖g + a • bilinCovector A d‖[A,*] ^ (2 : ℕ) = ‖shift‖[A,*] ^ (2 : ℕ) := by
      rfl
    _ = shift (A.dualPreimage Fact.out shift.toLinearMap) := hpair_shift
    _ = shift (u + a • d) := by
          rw [hpreimage]
    _ = g (u + a • d) + a * (bilinCovector A d) (u + a • d) := by
          simp [shift]
    _ = A u (u + a • d) + a * A d (u + a • d) := by
      rw [hgu]
      simp [bilinCovector]
    _ = A u u + a * A u d + (a * A d u + a ^ (2 : ℕ) * A d d) := by
          rw [(A u).map_add, (A d).map_add, (A u).map_smul, (A d).map_smul]
          ring
    _ = A u u + 2 * a * g d + a ^ (2 : ℕ) * ‖d‖[A] ^ (2 : ℕ) := by
          rw [hud, hdu, hdd]
          ring
    _ = ‖g‖[A,*] ^ (2 : ℕ) + 2 * a * g d + a ^ (2 : ℕ) * ‖d‖[A] ^ (2 : ℕ) := by
          rw [hpair_g]

/-- Helper for Lemma 4.3.3: the associated symmetric form measures the step displacement by the
same radius `r_M(x)` as the original form `B`. -/
lemma associated_stepDisplacement_norm_eq_residual
    {M : ℝ} (step : CubicNewtonStep B f M) (x : E) :
    ‖step x - x‖[B.toQuadraticMap.associated] = r[step](x) := by
  -- This is the stable norm-transport identity needed when the proof moves to the associated form.
  rw [associated_primal_norm_eq B (step x - x), CubicNewtonStep.residual_apply]

/-- Helper for Lemma 4.3.3: if the `A`-radius of the displacement vanishes, positive
definiteness forces `d = 0`, so the lower bound degenerates to the trivial identity `0 ≥ 0`. -/
lemma dualPairingLowerBoundOfDualShiftBoundZero
    {A : BilinForm ℝ E} [Fact A.toQuadraticMap.PosDef]
    {M Mf : ℝ}
    (d : E) (g : E →L[ℝ] ℝ)
    (hd0 : ‖d‖[A] = 0) :
    g (-d) ≥
      (1 / (M * ‖d‖[A])) * ‖g‖[A,*] ^ (2 : ℕ) +
        ((M ^ (2 : ℕ) - Mf ^ (2 : ℕ)) / (4 * M)) * ‖d‖[A] ^ (3 : ℕ) := by
  -- Vanishing `A`-radius forces `d = 0`, so every term in the target inequality collapses.
  have hd : d = 0 := by
    rw [LinearMap.BilinForm.primalSeminorm_apply] at hd0
    have hA_nonneg : 0 ≤ (A d) d := by
      change 0 ≤ A.toQuadraticMap d
      exact QuadraticMap.PosDef.nonneg Fact.out d
    have hsq0 : (Real.sqrt ((A d) d)) ^ (2 : ℕ) = 0 := by
      rw [hd0]
      norm_num
    have hdd_zero : (A d) d = 0 := by
      calc
        (A d) d = (Real.sqrt ((A d) d)) ^ (2 : ℕ) := by
          symm
          simpa [pow_two] using (Real.sq_sqrt hA_nonneg)
        _ = 0 := hsq0
    exact (QuadraticMap.PosDef.anisotropic Fact.out d) <| by
      change A.toQuadraticMap d = 0
      simpa using hdd_zero
  simp [hd]

/-- Helper for Lemma 4.3.3: in the positive-radius branch, squaring the shifted dual estimate and
expanding the `A.dualPreimage` expression yields the full algebraic lower bound. -/
lemma dualPairingLowerBoundOfDualShiftBoundPos
    {A : BilinForm ℝ E} [Fact A.toQuadraticMap.PosDef]
    (hSymm : A.IsSymm) {M Mf : ℝ} (hM : 0 < M)
    (d : E) (g : E →L[ℝ] ℝ)
    (hd_pos : 0 < ‖d‖[A])
    (hshift :
      ‖g + (((M / 2 : ℝ) * ‖d‖[A]) • bilinCovector A d)‖[A,*] ≤
        ((Mf : ℝ) / 2) * ‖d‖[A] ^ (2 : ℕ)) :
    g (-d) ≥
      (1 / (M * ‖d‖[A])) * ‖g‖[A,*] ^ (2 : ℕ) +
        ((M ^ (2 : ℕ) - Mf ^ (2 : ℕ)) / (4 * M)) * ‖d‖[A] ^ (3 : ℕ) := by
  let r : ℝ := ‖d‖[A]
  let a : ℝ := ((M / 2 : ℝ) * r)
  let shift : E →L[ℝ] ℝ := g + (a • bilinCovector A d)
  have hshift_nonneg : 0 ≤ ‖shift‖[A,*] := by
    rw [LinearMap.BilinForm.dualNorm_apply_strongDual A hSymm Fact.out shift]
    exact Real.sqrt_nonneg _
  have hshift_rhs_nonneg : 0 ≤ ((Mf : ℝ) / 2) * r ^ (2 : ℕ) := by
    exact le_trans hshift_nonneg <| by
      simpa [r, a, shift] using hshift
  have hsq :
      ‖shift‖[A,*] ^ (2 : ℕ) ≤
        (((Mf : ℝ) / 2) * r ^ (2 : ℕ)) ^ (2 : ℕ) := by
    exact (sq_le_sq₀ hshift_nonneg hshift_rhs_nonneg).2 <| by
      simpa [r, a, shift] using hshift
  have hleft_expand :
      ‖shift‖[A,*] ^ (2 : ℕ) =
        ‖g‖[A,*] ^ (2 : ℕ) + M * r * g d +
          (M ^ (2 : ℕ) / 4) * r ^ (4 : ℕ) := by
    -- Reuse the standalone quadratic expansion for the shifted dual norm.
    calc
      ‖shift‖[A,*] ^ (2 : ℕ) = ‖g + a • bilinCovector A d‖[A,*] ^ (2 : ℕ) := by
            rfl
      _ = ‖g‖[A,*] ^ (2 : ℕ) + 2 * a * g d + a ^ (2 : ℕ) * ‖d‖[A] ^ (2 : ℕ) := by
            exact shiftedDualNormSq_eq hSymm g d a
      _ = ‖g‖[A,*] ^ (2 : ℕ) + M * r * g d +
            (M ^ (2 : ℕ) / 4) * r ^ (4 : ℕ) := by
            dsimp [a, r]
            ring
  have hrhs_sq :
      (((Mf : ℝ) / 2) * r ^ (2 : ℕ)) ^ (2 : ℕ) =
        ((Mf ^ (2 : ℕ)) / 4) * r ^ (4 : ℕ) := by
    ring_nf
  have hbound :
      ‖g‖[A,*] ^ (2 : ℕ) + M * r * g d +
          (M ^ (2 : ℕ) / 4) * r ^ (4 : ℕ) ≤
        ((Mf ^ (2 : ℕ)) / 4) * r ^ (4 : ℕ) := by
    rw [hleft_expand, hrhs_sq] at hsq
    exact hsq
  have hbound' :
      ‖g‖[A,*] ^ (2 : ℕ) + M * r * g d ≤
        ((Mf ^ (2 : ℕ) - M ^ (2 : ℕ)) / 4) * r ^ (4 : ℕ) := by
    nlinarith [hbound]
  have hnum :
      M * r * g (-d) ≥
        ‖g‖[A,*] ^ (2 : ℕ) +
          ((M ^ (2 : ℕ) - Mf ^ (2 : ℕ)) / 4) * r ^ (4 : ℕ) := by
    -- Move the cross term to the target side and rewrite it through `g (-d) = -g d`.
    have hneg : g (-d) = -g d := by
      simp
    rw [hneg]
    nlinarith [hbound']
  -- Divide the numerator inequality by the positive factor `M * r`.
  have hMr_pos : 0 < M * r := by
    dsimp [r]
    exact mul_pos hM hd_pos
  have hquot :
      (‖g‖[A,*] ^ (2 : ℕ) +
          ((M ^ (2 : ℕ) - Mf ^ (2 : ℕ)) / 4) * r ^ (4 : ℕ)) / (M * r) ≤
        g (-d) := by
    apply (div_le_iff₀ hMr_pos).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hnum
  have hrepr :
      (‖g‖[A,*] ^ (2 : ℕ) +
          ((M ^ (2 : ℕ) - Mf ^ (2 : ℕ)) / 4) * r ^ (4 : ℕ)) / (M * r) =
        (1 / (M * r)) * ‖g‖[A,*] ^ (2 : ℕ) +
          ((M ^ (2 : ℕ) - Mf ^ (2 : ℕ)) / (4 * M)) * r ^ (3 : ℕ) := by
    field_simp [hM.ne', hd_pos.ne']
  rw [← hrepr]
  exact hquot

/-- Helper for Lemma 4.3.3: once the shifted covector is controlled in the associated dual norm,
expanding the `A.dualPreimage` square gives the source lower bound on the gradient pairing. -/
lemma dual_pairing_lower_bound_of_dual_shift_bound
    {A : BilinForm ℝ E} [Fact A.toQuadraticMap.PosDef]
    (hSymm : A.IsSymm) {M Mf : ℝ} (hM : 0 < M)
    (d : E) (g : E →L[ℝ] ℝ)
    (hshift :
      ‖g + (((M / 2 : ℝ) * ‖d‖[A]) • bilinCovector A d)‖[A,*] ≤
        ((Mf : ℝ) / 2) * ‖d‖[A] ^ (2 : ℕ)) :
    g (-d) ≥
      (1 / (M * ‖d‖[A])) * ‖g‖[A,*] ^ (2 : ℕ) +
        ((M ^ (2 : ℕ) - Mf ^ (2 : ℕ)) / (4 * M)) * ‖d‖[A] ^ (3 : ℕ) := by
  by_cases hd0 : ‖d‖[A] = 0
  · -- The zero-radius branch collapses to the trivial identity after positivity forces `d = 0`.
    exact dualPairingLowerBoundOfDualShiftBoundZero d g hd0
  · have hd_nonneg : 0 ≤ ‖d‖[A] := by
      rw [LinearMap.BilinForm.primalSeminorm_apply]
      exact Real.sqrt_nonneg _
    have hd_pos : 0 < ‖d‖[A] := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    -- In the positive-radius branch, reuse the already-expanded algebraic estimate verbatim.
    exact dualPairingLowerBoundOfDualShiftBoundPos hSymm hM d g hd_pos hshift

/-- Helper for Lemma 4.3.3: the coefficient from `(4.3.13)` dominates the sigma-dependent
coefficient from `(4.3.14)` once `M ≥ M_f / σ` with `σ ∈ (0, 1]`. -/
lemma sigma_cubic_coefficient_lower_bound
    {M σ : ℝ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1)
    (hMσ : M ≥ (1 / σ) * (Mf : ℝ))
    (hM : 0 < M) :
    ((1 - σ ^ (2 : ℕ)) / 4 : ℝ) * M ≤
      (M ^ (2 : ℕ) - (Mf : ℝ) ^ (2 : ℕ)) / (4 * M) := by
  have hσ_pos : 0 < σ := hσ.1
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hMf_le : (Mf : ℝ) ≤ σ * M := by
    have hσ_mul :=
      mul_le_mul_of_nonneg_left hMσ hσ_pos.le
    calc
      (Mf : ℝ) = σ * ((1 / σ) * (Mf : ℝ)) := by
        field_simp [hσ_ne]
      _ ≤ σ * M := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hσ_mul
  have hsq : (Mf : ℝ) ^ (2 : ℕ) ≤ σ ^ (2 : ℕ) * M ^ (2 : ℕ) := by
    nlinarith
  field_simp [hM.ne']
  nlinarith


end
