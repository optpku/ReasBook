/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_2
import ReasLib.Analysis.Convex.ClosedLinearTilt
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_2_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_0_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_5

-- Declarations for this item will be appended below by the statement pipeline.

open InnerProductSpace
open scoped Gradient NewtonDecrement AuxiliaryCentralPathNewtonDecrement DikinEllipsoidNotation
  HessianLocalNorm

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem selfConcordant_contDiffAt_two
    {dom : Set E} {f : E → ℝ} {M : NNReal} [hs : IsSelfConcordantOnWith dom M f] :
    Fact (∀ y ∈ dom, ContDiffAt ℝ 2 f y) :=
  ⟨fun _ hy ↦ (hs.contDiffOn.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    (hs.isOpen_domain.mem_nhds hy)⟩

/-- Closedness of the objective is preserved along the auxiliary path. -/
instance auxiliaryCentralPathObjective_closed
    {dom : Set E} {f : E → ℝ}
    [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))] (y0 : dom) (t : ℝ) :
    Fact (ClosedConvexFunction (fenchelPrimalExtension dom (auxiliaryCentralPathObjective f y0 t))) := by
  refine ⟨?_⟩
  simpa only [auxiliaryCentralPathObjective, ContinuousLinearMap.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply] using!
    hcl.out.sub_continuousLinearMap (t • ((toDual ℝ E) (∇ f (y0 : E)) : E →L[ℝ] ℝ))

/-- A linear tilt preserves the positive-definite-Hessian owner on `dom`. -/
instance auxiliaryCentralPathObjective_hasPositiveDefiniteHessianOn
    {dom : Set E} (f : E → ℝ) [HasPositiveDefiniteHessianOn dom f]
    [hreg : Fact (∀ x ∈ dom, ContDiffAt ℝ 2 f x)]
    (y0 : dom) (t : ℝ) :
    HasPositiveDefiniteHessianOn dom (auxiliaryCentralPathObjective f y0 t) where
  isPositive {x} hx := by
    rw [auxiliaryCentralPathObjective_hessian_eq _ _ _ _ (hreg.out _ hx)]
    exact
      (HasPositiveDefiniteHessianOn.hessian_isPositive_of_mem hx : (hessian f x).IsPositive)
  posdef {x} hx {u} hu := by
    rw [auxiliaryCentralPathObjective_hessian_eq _ _ _ _ (hreg.out _ hx)]
    exact
      (HasPositiveDefiniteHessianOn.posdef hx hu : 0 < inner ℝ u (hessian f x u))

/-- The Hessian of the tilted objective `ψ(t; ·)` is nondegenerate at every domain point once the
ambient objective carries the chapter's positive-definite-Hessian owner. -/
theorem auxiliaryCentralPathObjective_hessian_det_ne_zero
    {dom : Set E} (f : E → ℝ) [HasPositiveDefiniteHessianOn dom f]
    (M : NNReal) [IsSelfConcordantOnWith dom M f]
    (y0 : dom) (t : ℝ) {y : E} (hy : y ∈ dom) :
    (hessian (auxiliaryCentralPathObjective f y0 t) y).det ≠ 0 := by
  have hdet : (hessian f y).det ≠ 0 := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem hy
  have hreg := selfConcordant_contDiffAt_two (dom := dom) (f := f) (M := M)
  rwa [auxiliaryCentralPathObjective_hessian_eq _ _ _ _ (hreg.out _ hy)]

/-- The approximate centering condition for the tilted objective `ψ(t; ·)` at `y`, expressed as
the bound `λ_{ψ(t; ·)}(y) ≤ β / M_f` on the canonical domain-membership Newton-decrement surface
for the tilted objective, with the positive self-concordance parameter carried on the canonical
`NNRealˣ` surface. -/
def satisfies_approximate_centering_condition
    {dom : Set E} (f : E → ℝ) [HasPositiveDefiniteHessianOn dom f]
    (y0 : dom) (t : ℝ) (y : E) (hy : y ∈ dom) (Mf : NNRealˣ)
    (β : ℝ) : Prop :=
  let ψ := auxiliaryCentralPathObjective f y0 t
  Real.sqrt (inner ℝ (∇ ψ y) ((hessian ψ y).inverse (∇ ψ y))) ≤ β / (Mf : ℝ)

-- Proof sketch: unfold `satisfies_approximate_centering_condition`.
/-- Expanding `satisfies_approximate_centering_condition` recovers the inequality
`λ_{ψ(t; ·)}(y) ≤ β / M_f`. -/
theorem satisfies_approximate_centering_condition_iff
    {dom : Set E} (f : E → ℝ) [HasPositiveDefiniteHessianOn dom f]
    [hreg : Fact (∀ x ∈ dom, ContDiffAt ℝ 2 f x)]
    (y0 : dom) (t : ℝ) (y : E) (hy : y ∈ dom) (Mf : NNRealˣ) (β : ℝ) :
    satisfies_approximate_centering_condition f y0 t y hy Mf β ↔
      λ[auxiliaryCentralPathObjective f y0 t; y | hy] ≤ β / (Mf : ℝ) := by
  rw [NewtonDecrement.ofPosDefMem_def]
  rfl

variable {dom : Set E} {f : E → ℝ} {Mf : NNRealˣ}

/-- Helper for Lemma 5.2.2: the Hessian operator induces the positive-definite bilinear form
used by the Chapter 5 dual local norm. -/
private theorem hessianBilinPosDefOfIsPositiveOfIsInvertible
    {F : E → ℝ} {x : E} (hPos : (hessian F x).IsPositive)
    (hInv : (hessian F x).IsInvertible) :
    ((((innerSL ℝ).comp (hessian F x)).toBilinForm).toQuadraticMap).PosDef := by
  -- Expand the Hessian bilinear form and read positive definiteness off the Hessian owner.
  rw [QuadraticMap.posDef_iff_nonneg]
  refine ⟨?_, ?_⟩
  · intro u
    change 0 ≤ inner ℝ (hessian F x u) u
    simpa [real_inner_comm] using hPos.inner_nonneg_right u
  · intro u hu
    change inner ℝ (hessian F x u) u = 0 at hu
    have hHu : hessian F x u = 0 := by
      obtain ⟨m, w, hA⟩ := (ContinuousLinearMap.isPositive_iff_eq_sum_rankOne).mp hPos
      rw [hA] at hu ⊢
      have hsum : ∑ j : Fin m, (inner ℝ (w j) u) ^ (2 : ℕ) = 0 := by
        simpa [Finset.sum_apply, InnerProductSpace.rankOne_apply, sum_inner, real_inner_smul_left,
          pow_two] using hu
      have hw : ∀ i : Fin m, inner ℝ (w i) u = 0 := by
        intro i
        exact sq_eq_zero_iff.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ ↦ sq_nonneg (inner ℝ (w j) u))).mp hsum i (by simp)
      simp [Finset.sum_apply, InnerProductSpace.rankOne_apply, hw]
    simpa using hInv.injective (by simpa using hHu)

/-- Helper for Lemma 5.2.2: the Chapter 2 dual norm is bounded above on the image of the
closed primal unit ball, so `le_csSup` can be used pointwise. -/
private theorem seminormDualNormBddAboveInnerImageClosedBall
    (p : Seminorm ℝ E) [p.IsNorm] (g : E) :
    BddAbove ((fun y : E ↦ inner ℝ g y) '' p.closedBall 0 1) := by
  -- A global norm bound on the primal unit ball gives a uniform upper bound on the image.
  obtain ⟨C, hC_pos, hnorm_le⟩ := p.exists_norm_le_mul
  refine ⟨‖g‖ * C, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  have hy_norm : ‖y‖ ≤ C := by
    have hpy : p y ≤ 1 := by
      simpa [Seminorm.mem_closedBall_zero] using hy
    calc
      ‖y‖ ≤ C * p y := hnorm_le y
      _ ≤ C * 1 := by
        gcongr
      _ = C := by
        ring
  calc
    inner ℝ g y ≤ ‖g‖ * ‖y‖ := real_inner_le_norm _ _
    _ ≤ ‖g‖ * C := by
      gcongr

/-- Helper for Lemma 5.2.2: the Chapter 2 dual norm is subadditive after passing through the
Riesz identification. -/
private theorem seminormDualNormAddLe
    (p : Seminorm ℝ E) [p.IsNorm] (g h : E) :
    Seminorm.dualNorm p (g + h) ≤ Seminorm.dualNorm p g + Seminorm.dualNorm p h := by
  -- Evaluate the sum on a shared unit-ball witness and bound each term separately.
  rw [Seminorm.dualNorm_apply]
  refine csSup_le ?_ ?_
  · exact ⟨0, ⟨0, by simp, by simp⟩⟩
  · rintro z ⟨u, hu, rfl⟩
    have hu_ball : u ∈ p.closedBall 0 1 := by
      simpa [Seminorm.mem_closedBall_zero] using hu
    have hg_le : inner ℝ g u ≤ Seminorm.dualNorm p g := by
      have hmem : inner ℝ g u ∈ ((fun y : E ↦ inner ℝ g y) '' p.closedBall 0 1) :=
        ⟨u, hu_ball, rfl⟩
      exact le_csSup (seminormDualNormBddAboveInnerImageClosedBall p g) hmem
    have hh_le : inner ℝ h u ≤ Seminorm.dualNorm p h := by
      have hmem : inner ℝ h u ∈ ((fun y : E ↦ inner ℝ h y) '' p.closedBall 0 1) :=
        ⟨u, hu_ball, rfl⟩
      exact le_csSup (seminormDualNormBddAboveInnerImageClosedBall p h) hmem
    calc
      inner ℝ (g + h) u = inner ℝ g u + inner ℝ h u := by
        rw [inner_add_left]
      _ ≤ Seminorm.dualNorm p g + Seminorm.dualNorm p h := add_le_add hg_le hh_le

/-- Helper for Lemma 5.2.2: at a fixed domain point, the Hessian dual local norm is subadditive
on covectors. -/
theorem hessianDualLocalNorm_ofPosDefMem_add_le
    {dom : Set E} {F : E → ℝ} [HasPositiveDefiniteHessianOn dom F]
    {x : E} (hx : x ∈ dom) (g₁ g₂ : StrongDual ℝ E) :
    HessianDualLocalNorm.ofPosDefMem F hx (g₁ + g₂) ≤
      HessianDualLocalNorm.ofPosDefMem F hx g₁ +
        HessianDualLocalNorm.ofPosDefMem F hx g₂ := by
  let hPos : (hessian F x).IsPositive := HasPositiveDefiniteHessianOn.hessian_isPositive_of_mem hx
  let hInv : (hessian F x).IsInvertible :=
    hessian_isInvertible_of_det_ne_zero
      (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem hx)
  let B : LinearMap.BilinForm ℝ E := ((innerSL ℝ).comp (hessian F x)).toBilinForm
  let hBPos : B.toQuadraticMap.PosDef :=
    hessianBilinPosDefOfIsPositiveOfIsInvertible hPos hInv
  let p : Seminorm ℝ E := B.primalSeminorm hBPos
  let v₁ : E := (InnerProductSpace.toDual ℝ E).symm g₁
  let v₂ : E := (InnerProductSpace.toDual ℝ E).symm g₂
  have hBPos_eq :
      hessianBilinPosDefOfIsPositiveOfIsInvertible hPos hInv = hBPos :=
    Subsingleton.elim _ _
  have hsum :
      Seminorm.dualNorm p (v₁ + v₂) ≤ Seminorm.dualNorm p v₁ + Seminorm.dualNorm p v₂ :=
    seminormDualNormAddLe p v₁ v₂
  have hleft :
      HessianDualLocalNorm.ofPosDefMem F hx (g₁ + g₂) =
        Seminorm.dualNorm p (v₁ + v₂) := by
    trans B.dualNorm hBPos ((g₁ + g₂).toLinearMap)
    · simp [HessianDualLocalNorm.ofPosDefMem, dualLocalNorm, B]
      change
        B.dualNorm (hessianBilinPosDefOfIsPositiveOfIsInvertible hPos hInv)
            ((g₁ + g₂).toLinearMap) =
          B.dualNorm hBPos ((g₁ + g₂).toLinearMap)
      rw [hBPos_eq]
    · symm
      simpa [p, v₁, v₂] using
        (LinearMap.BilinForm.seminormDualNorm_eq_dualNorm_toDual B hBPos (v₁ + v₂))
  have hg₁ :
      HessianDualLocalNorm.ofPosDefMem F hx g₁ =
        Seminorm.dualNorm p v₁ := by
    trans B.dualNorm hBPos g₁.toLinearMap
    · simp [HessianDualLocalNorm.ofPosDefMem, dualLocalNorm, B]
      change
        B.dualNorm (hessianBilinPosDefOfIsPositiveOfIsInvertible hPos hInv) g₁.toLinearMap =
          B.dualNorm hBPos g₁.toLinearMap
      rw [hBPos_eq]
    · symm
      simpa [p, v₁] using
        (LinearMap.BilinForm.seminormDualNorm_eq_dualNorm_toDual B hBPos v₁)
  have hg₂ :
      HessianDualLocalNorm.ofPosDefMem F hx g₂ =
        Seminorm.dualNorm p v₂ := by
    trans B.dualNorm hBPos g₂.toLinearMap
    · simp [HessianDualLocalNorm.ofPosDefMem, dualLocalNorm, B]
      change
        B.dualNorm (hessianBilinPosDefOfIsPositiveOfIsInvertible hPos hInv) g₂.toLinearMap =
          B.dualNorm hBPos g₂.toLinearMap
      rw [hBPos_eq]
    · symm
      simpa [p, v₂] using
        (LinearMap.BilinForm.seminormDualNorm_eq_dualNorm_toDual B hBPos v₂)
  calc
    HessianDualLocalNorm.ofPosDefMem F hx (g₁ + g₂) =
        Seminorm.dualNorm p (v₁ + v₂) := hleft
    _ ≤ Seminorm.dualNorm p v₁ + Seminorm.dualNorm p v₂ := hsum
    _ = HessianDualLocalNorm.ofPosDefMem F hx g₁ +
          HessianDualLocalNorm.ofPosDefMem F hx g₂ := by
      rw [← hg₁, ← hg₂]

/-- Helper for Lemma 5.2.2: the Hessian dual local norm is even on covectors at a fixed domain
point. -/
theorem hessianDualLocalNorm_ofPosDefMem_neg
    {dom : Set E} {F : E → ℝ} [HasPositiveDefiniteHessianOn dom F]
    {x : E} (hx : x ∈ dom) (g : StrongDual ℝ E) :
    HessianDualLocalNorm.ofPosDefMem F hx (-g) =
      HessianDualLocalNorm.ofPosDefMem F hx g := by
  -- Expanding both sides shows that the two minus signs cancel inside the inverse-Hessian pairing.
  rw [HessianDualLocalNorm.ofPosDefMem_def, HessianDualLocalNorm.ofPosDefMem_def]
  simp

/-- Helper for Lemma 5.2.2: fixed-point Hessian dual local norms pull out absolute scalar
factors. -/
theorem hessianDualLocalNorm_ofPosDefMem_smul
    {dom : Set E} {F : E → ℝ} [HasPositiveDefiniteHessianOn dom F]
    {x : E} (hx : x ∈ dom) (v : E) (a : ℝ) :
    HessianDualLocalNorm.ofPosDefMem F hx ((toDual ℝ E) (a • v)) =
      |a| * HessianDualLocalNorm.ofPosDefMem F hx ((toDual ℝ E) v) := by
  let hPos : (hessian F x).IsPositive := HasPositiveDefiniteHessianOn.hessian_isPositive_of_mem hx
  let hInv : (hessian F x).IsInvertible :=
    hessian_isInvertible_of_det_ne_zero
      (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem hx)
  by_cases ha : 0 ≤ a
  · -- Nonnegative scalars pull out directly by positive homogeneity.
    simpa [HessianDualLocalNorm.ofPosDefMem, smul_eq_mul, abs_of_nonneg ha] using
      dualLocalNorm_smul_nonneg F x hPos hInv ((toDual ℝ E) v) ha
  · have ha_lt : a < 0 := lt_of_not_ge ha
    have hneg_nonneg : 0 ≤ -a := by linarith
    calc
      HessianDualLocalNorm.ofPosDefMem F hx ((toDual ℝ E) (a • v)) =
          HessianDualLocalNorm.ofPosDefMem F hx (((-a : ℝ)) • (toDual ℝ E (-v))) := by
        simp
      _ = (-a) * HessianDualLocalNorm.ofPosDefMem F hx (toDual ℝ E (-v)) := by
        simpa [HessianDualLocalNorm.ofPosDefMem, smul_eq_mul] using
          dualLocalNorm_smul_nonneg F x hPos hInv (toDual ℝ E (-v)) hneg_nonneg
      _ = (-a) * HessianDualLocalNorm.ofPosDefMem F hx (toDual ℝ E v) := by
        have hneg :
            HessianDualLocalNorm.ofPosDefMem F hx (toDual ℝ E (-v)) =
              HessianDualLocalNorm.ofPosDefMem F hx (toDual ℝ E v) := by
          simpa using hessianDualLocalNorm_ofPosDefMem_neg hx ((toDual ℝ E) v)
        rw [hneg]
      _ = |a| * HessianDualLocalNorm.ofPosDefMem F hx (toDual ℝ E v) := by
        simp [abs_of_neg ha_lt]

/-- A linear tilt preserves the Chapter 5 self-concordance owner, so the updated path parameter
`t₊` determines a canonical intermediate Newton step for `ψ(t₊; ·)` on the same domain. -/
theorem auxiliaryCentralPathObjective_isSelfConcordantOnWith
    (f : E → ℝ) (Mf : NNReal) [IsSelfConcordantOnWith dom Mf f]
    (y0 : dom) (t : ℝ) :
    IsSelfConcordantOnWith dom Mf (auxiliaryCentralPathObjective f y0 t) := by
  -- Recast the tilt as a zero-quadratic affine perturbation and invoke Corollary 5.1.2.
  let hf : IsSelfConcordantOnWith dom Mf f := inferInstance
  have he : auxiliaryCentralPathObjective f y0 t =
      f + quadraticAffineObjective 0 (-t • ∇ f (y0 : E)) (0 : E →L[ℝ] E) := by
    ext y
    simp [auxiliaryCentralPathObjective, quadraticAffineObjective_zero_operator,
      real_inner_smul_left, sub_eq_add_neg]
  rw [he]
  rw [add_comm]
  exact
    hf.add_quadraticAffineObjective 0 (-(t : ℝ) • ∇ f (y0 : E)) (0 : E →L[ℝ] E)
      ContinuousLinearMap.isPositive_zero

private instance auxiliaryCentralPathObjective_instIsSelfConcordantOnWith
    (y0 : dom) (t : ℝ) [IsSelfConcordantOnWith dom (Mf : NNReal) f] :
    IsSelfConcordantOnWith dom (Mf : NNReal) (auxiliaryCentralPathObjective f y0 t) :=
  auxiliaryCentralPathObjective_isSelfConcordantOnWith f (Mf : NNReal) y0 t

/-- Helper for Lemma 5.2.2: the fixed-point Hessian dual local norm for a tilted objective does
not depend on the path parameter because the tilt leaves the Hessian unchanged. -/
theorem auxiliaryCentralPathObjective_dualLocalNorm_eq
    (f : E → ℝ) [HasPositiveDefiniteHessianOn dom f]
    [hreg : Fact (∀ x ∈ dom, ContDiffAt ℝ 2 f x)]
    (y0 : dom) {y : E} (hy : y ∈ dom) (t t' : ℝ) (g : StrongDual ℝ E) :
    HessianDualLocalNorm.ofPosDefMem (auxiliaryCentralPathObjective f y0 t') hy g =
      HessianDualLocalNorm.ofPosDefMem (auxiliaryCentralPathObjective f y0 t) hy g := by
  -- Both sides expand to the same inverse-Hessian pairing because the Hessian is unchanged.
  rw [HessianDualLocalNorm.ofPosDefMem_def, HessianDualLocalNorm.ofPosDefMem_def]
  rw [auxiliaryCentralPathObjective_hessian_eq _ _ _ _ (hreg.out _ hy),
    auxiliaryCentralPathObjective_hessian_eq _ _ _ _ (hreg.out _ hy)]

/-- Helper for Lemma 5.2.2: the determinant-based decrement from Theorem 5.2.2 agrees with the
domain-membership centering decrement on the same tilted objective. -/
private theorem auxiliaryCentralPathObjective_ndec_eq_centeringDecrement
    [IsSelfConcordantOnWith dom (Mf : NNReal) f] [HasPositiveDefiniteHessianOn dom f]
    [hreg : Fact (∀ x ∈ dom, ContDiffAt ℝ 2 f x)]
    (y0 : dom) (t : ℝ) {y : E} (hy : y ∈ dom)
    (hH : (hessian (auxiliaryCentralPathObjective f y0 t) y).det ≠ 0) :
    ndec((auxiliaryCentralPathObjective f y0 t), y, (Mf : NNReal), hy, hH) =
      λ[auxiliaryCentralPathObjective f y0 t; y | hy] := by
  -- Both decrement owners reduce to the same inverse-Hessian quadratic form.
  rw [NewtonDecrement.ofDetNeZero_def, NewtonDecrement.ofPosDefMem_def]

/-- Helper for Lemma 5.2.2: the base dual local norm of `∇ f (y₀)` at `y`. -/
abbrev pathFollowingObjectiveNorm
    {dom : Set E} (f : E → ℝ) [HasPositiveDefiniteHessianOn dom f]
    (y0 : dom) (y : E) (hy : y ∈ dom) : ℝ :=
  HessianDualLocalNorm.ofPosDefMem f hy
    ((toDual ℝ E) (∇ f (y0 : E)))

/-- Helper for Lemma 5.2.2: changing the path parameter from `t` to `t'` changes the centering
decrement at the fixed point `y` by at most `|t' - t| ‖∇ f(y₀)‖*_y`. -/
theorem auxiliaryCentralPathObjective_decrement_le_add_objectiveNorm_mul_abs_sub
    [HasPositiveDefiniteHessianOn dom f]
    [hreg : Fact (∀ x ∈ dom, ContDiffAt ℝ 2 f x)]
    (y0 : dom) {y : E} (hy : y ∈ dom) (t t' : ℝ) :
    λ[auxiliaryCentralPathObjective f y0 t'; y | hy] ≤
      λ[auxiliaryCentralPathObjective f y0 t; y | hy] +
        |t' - t| * pathFollowingObjectiveNorm f y0 y hy := by
  let ψ := auxiliaryCentralPathObjective f y0 t
  let g0 := ∇ f (y0 : E)
  have ht' :
      λ[auxiliaryCentralPathObjective f y0 t'; y | hy] =
        HessianDualLocalNorm.ofPosDefMem ψ hy
          ((toDual ℝ E) (∇ f y - (t' : ℝ) • g0)) := by
    -- Rewrite the new decrement on the fixed Hessian surface of `ψ(t; ·)`.
    change
      HessianDualLocalNorm.ofPosDefMem (auxiliaryCentralPathObjective f y0 t') hy
        ((toDual ℝ E) (∇ (auxiliaryCentralPathObjective f y0 t') y)) = _
    rw [auxiliaryCentralPathObjective_dualLocalNorm_eq f y0 hy t t']
    rw [auxiliaryCentralPathObjective_gradient_eq f y0 t' y
      ((hreg.out _ hy).differentiableAt (by norm_num))]
  have ht :
      λ[auxiliaryCentralPathObjective f y0 t; y | hy] =
        HessianDualLocalNorm.ofPosDefMem ψ hy
          ((toDual ℝ E) (∇ f y - (t : ℝ) • g0)) := by
    -- Expand the old decrement on the same fixed Hessian surface.
    rw [NewtonDecrement.ofPosDefMem_def, HessianDualLocalNorm.ofPosDefMem_def]
    simp only [ψ, g0, auxiliaryCentralPathObjective_gradient_eq f y0 t y
      ((hreg.out _ hy).differentiableAt (by norm_num)), LinearIsometryEquiv.symm_apply_apply,
      InnerProductSpace.toDual_apply_apply]
  have hsplit :
      ∇ f y - (t' : ℝ) • g0 =
        (∇ f y - (t : ℝ) • g0) + (t - t') • g0 := by
    -- The shifted gradients differ by the single affine perturbation term.
    rw [sub_smul]
    abel
  have hnorm_eq :
      HessianDualLocalNorm.ofPosDefMem ψ hy ((toDual ℝ E) g0) =
        pathFollowingObjectiveNorm f y0 y hy := by
    -- Setting the tilt parameter to `0` identifies the fixed Hessian surface with the original one.
    -- The tilt does not change the Hessian.
    rw [HessianDualLocalNorm.ofPosDefMem_def, pathFollowingObjectiveNorm, HessianDualLocalNorm.ofPosDefMem_def]
    rw [auxiliaryCentralPathObjective_hessian_eq _ _ _ _ (hreg.out _ hy)]
  calc
    λ[auxiliaryCentralPathObjective f y0 t'; y | hy] =
        HessianDualLocalNorm.ofPosDefMem ψ hy
          (((toDual ℝ E) (∇ f y - (t : ℝ) • g0)) +
            ((toDual ℝ E) ((t - t') • g0))) := by
      rw [ht']
      congr 1
      rw [← map_add]
      simp [hsplit]
    _ ≤ HessianDualLocalNorm.ofPosDefMem ψ hy
          ((toDual ℝ E) (∇ f y - (t : ℝ) • g0)) +
        HessianDualLocalNorm.ofPosDefMem ψ hy
          ((toDual ℝ E) ((t - t') • g0)) := by
      exact hessianDualLocalNorm_ofPosDefMem_add_le hy _ _
    _ = λ[auxiliaryCentralPathObjective f y0 t; y | hy] +
        HessianDualLocalNorm.ofPosDefMem ψ hy
          ((toDual ℝ E) ((t - t') • g0)) := by
      rw [← ht]
    _ = λ[auxiliaryCentralPathObjective f y0 t; y | hy] +
        |t - t'| * HessianDualLocalNorm.ofPosDefMem ψ hy ((toDual ℝ E) g0) := by
      rw [hessianDualLocalNorm_ofPosDefMem_smul hy g0 (t - t')]
    _ = λ[auxiliaryCentralPathObjective f y0 t; y | hy] +
        |t' - t| * pathFollowingObjectiveNorm f y0 y hy := by
      rw [abs_sub_comm, hnorm_eq]

private instance pathFollowingUpdate_auxiliaryCentralPathObjective_isSelfConcordantOnWith
    (y0 : dom) (t : ℝ) [IsSelfConcordantOnWith dom (Mf : NNReal) f] :
    IsSelfConcordantOnWith dom (Mf : NNReal) (auxiliaryCentralPathObjective f y0 t) :=
  auxiliaryCentralPathObjective_isSelfConcordantOnWith f (Mf : NNReal) y0 t

/-- The path-following map sending `(t, y)` to the intermediate Newton update `(t₊, y₊)` for the
tilted objective based at `y₀` and path increment parameter `γ`, defined on the canonical
positive-definite-Hessian owner over `dom`. The scalar update is the ordinary expression
`t₊ = t - γ / (M_f ‖∇ f(y₀)‖*_y)`, so the denominator positivity is kept explicit as part of the
input data. The vector update is the canonical intermediate Newton next point for the tilted
objective at the updated parameter `t₊`. -/
def pathFollowingUpdate
    {dom : Set E} (f : E → ℝ) (Mf : NNRealˣ) [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    (y0 : dom) (t : Set.Icc (0 : ℝ) 1) (y : E) (hy : y ∈ dom)
    (hObjectiveNorm :
      0 < HessianDualLocalNorm.ofPosDefMem f hy ((toDual ℝ E) (∇ f (y0 : E))))
    (gamma : ℝ) : ℝ × E :=
  let hMf : 0 < (Mf : ℝ) := by
    have hMfNNReal : 0 < (Mf : NNReal) := by
      exact pos_iff_ne_zero.mpr (Units.ne_zero Mf)
    exact_mod_cast hMfNNReal
  let denominator : Set.Ioi (0 : ℝ) :=
    ⟨(Mf : ℝ) * pathFollowingObjectiveNorm f y0 y hy, mul_pos hMf hObjectiveNorm⟩
  let tPlus :=
    (t : ℝ) - gamma / (denominator : ℝ)
  (tPlus,
    selfConcordantNewtonNextPoint
      (auxiliaryCentralPathObjective f y0 tPlus)
      (Mf : NNReal) .intermediate y hy
      (auxiliaryCentralPathObjective_hessian_det_ne_zero f (Mf : NNReal) y0 tPlus hy))

namespace PathFollowingUpdate

/-- Source-facing notation for the path-following map `𝒫_γ`, with the ambient objective data
kept explicit because they are not inferable from `(t, y)` alone. -/
scoped notation:max
  "𝒫[" f "; " Mf "; " y0 " | " hy "; " hObjectiveNorm "; " gamma "](" t ", " y ")" =>
  pathFollowingUpdate f Mf y0 t y hy hObjectiveNorm gamma

end PathFollowingUpdate

open scoped PathFollowingUpdate

-- Proof sketch: unfold `pathFollowingUpdate`.
/-- The first coordinate of `pathFollowingUpdate` is the scalar update
`t₊ = t - γ / (M_f ‖∇ f(y₀)‖*_y)`. -/
theorem pathFollowingUpdate_fst
    (f : E → ℝ) (Mf : NNRealˣ) [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    (y0 : dom) (t : Set.Icc (0 : ℝ) 1) (y : E) (hy : y ∈ dom)
    (hObjectiveNorm :
      0 < HessianDualLocalNorm.ofPosDefMem f hy ((toDual ℝ E) (∇ f (y0 : E))))
    (gamma : ℝ) :
    (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).1 =
      (t : ℝ) - gamma / ((Mf : ℝ) *
        HessianDualLocalNorm.ofPosDefMem f hy ((toDual ℝ E) (∇ f (y0 : E)))) := by
  simp [pathFollowingUpdate, pathFollowingObjectiveNorm]

/-- The second coordinate of `pathFollowingUpdate` is the canonical intermediate Newton next
point for the tilted objective at the updated parameter `t₊`. -/
theorem pathFollowingUpdate_snd
    (f : E → ℝ) (Mf : NNRealˣ) [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    (y0 : dom) (t : Set.Icc (0 : ℝ) 1) (y : E) (hy : y ∈ dom)
    (hObjectiveNorm :
      0 < HessianDualLocalNorm.ofPosDefMem f hy ((toDual ℝ E) (∇ f (y0 : E))))
    (gamma : ℝ) :
    (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).2 =
      selfConcordantNewtonNextPoint
        (auxiliaryCentralPathObjective f y0
          (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).1)
        (Mf : NNReal) .intermediate y hy
        (auxiliaryCentralPathObjective_hessian_det_ne_zero f (Mf : NNReal) y0
          (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).1 hy) := by
  simp only [pathFollowingUpdate, pathFollowingObjectiveNorm]

/-- The centering threshold `β = τ² (1 + τ + τ / (1 + τ + τ²))` used in the path-following
small-step estimate. -/
def pathFollowingCenteringBeta (τ : ℝ) : ℝ :=
  τ ^ (2 : ℕ) * (1 + τ + τ / (1 + τ + τ ^ (2 : ℕ)))

-- Proof sketch: unfold `pathFollowingCenteringBeta`.
/-- Expanding `pathFollowingCenteringBeta τ` recovers the textbook formula
`τ² (1 + τ + τ / (1 + τ + τ²))`. -/
theorem pathFollowingCenteringBeta_def (τ : ℝ) :
    pathFollowingCenteringBeta τ =
      τ ^ (2 : ℕ) * (1 + τ + τ / (1 + τ + τ ^ (2 : ℕ))) := rfl

/-- The admissible path-parameter increment bound
`τ - τ² (1 + τ + τ / (1 + τ + τ²))` from `(5.2.15)`. -/
def pathFollowingGammaRadius (τ : ℝ) : ℝ :=
  τ - pathFollowingCenteringBeta τ

-- Proof sketch: unfold `pathFollowingGammaRadius` and then rewrite with
-- `pathFollowingCenteringBeta_def`.
/-- Expanding `pathFollowingGammaRadius τ` gives the bound from `(5.2.15)`. -/
theorem pathFollowingGammaRadius_def (τ : ℝ) :
    pathFollowingGammaRadius τ =
      τ - τ ^ (2 : ℕ) * (1 + τ + τ / (1 + τ + τ ^ (2 : ℕ))) := by
  simp [pathFollowingGammaRadius, pathFollowingCenteringBeta]

/-- Helper for Lemma 5.2.2: the bound `λ₁ ≤ τ / M_f` with `τ ≤ 1 / 2` implies the cubic
smallness condition required by Theorem 5.2.2(5) and (6). -/
theorem pathFollowingIntermediateSmallness_of_scaled_le_half
    {δ τ : ℝ} (hδ_nonneg : 0 ≤ δ) (hscaled : (Mf : ℝ) * δ ≤ τ) (htau : τ ≤ 1 / 2) :
    (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ) +
      (Mf : ℝ) ^ (3 : ℕ) * δ ^ (3 : ℕ) ≤ 1 := by
  let s : ℝ := (Mf : ℝ) * δ
  have hMf_pos : 0 < (Mf : ℝ) := by
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hs_nonneg : 0 ≤ s := by
    exact mul_nonneg (le_of_lt hMf_pos) hδ_nonneg
  have hs_le_half : s ≤ 1 / 2 := le_trans hscaled htau
  have hcore : s + s ^ (2 : ℕ) + s ^ (3 : ℕ) ≤ 1 := by
    nlinarith
  have hs_eq :
      s + s ^ (2 : ℕ) + s ^ (3 : ℕ) =
        (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ) +
          (Mf : ℝ) ^ (3 : ℕ) * δ ^ (3 : ℕ) := by
    simp [s]
    ring
  rw [hs_eq] at hcore
  exact hcore

/-- Helper for Lemma 5.2.2: the explicit intermediate-step decrement coefficient from
Theorem 5.2.2(6) is bounded by `β(τ) / M_f` once `(M_f) δ ≤ τ ≤ 1 / 2`. -/
theorem pathFollowingExplicitIntermediateBound_le_centeringBeta_div
    {δ τ : ℝ} (hδ_nonneg : 0 ≤ δ) (hscaled : (Mf : ℝ) * δ ≤ τ) (htau : τ ≤ 1 / 2) :
    ((Mf : ℝ) * δ ^ (2 : ℕ)) *
        (1 + (Mf : ℝ) * δ +
          ((Mf : ℝ) * δ) /
            (1 + (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ))) ≤
      pathFollowingCenteringBeta τ / (Mf : ℝ) := by
  let s : ℝ := (Mf : ℝ) * δ
  have hMf_pos : 0 < (Mf : ℝ) := by
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hs_nonneg : 0 ≤ s := by
    exact mul_nonneg (le_of_lt hMf_pos) hδ_nonneg
  have hs_le : s ≤ τ := by
    simpa [s] using hscaled
  have hτ_nonneg : 0 ≤ τ := le_trans hs_nonneg hs_le
  have hden_s_pos : 0 < 1 + s + s ^ (2 : ℕ) := by positivity
  have hden_τ_pos : 0 < 1 + τ + τ ^ (2 : ℕ) := by positivity
  have hs_sq_le : s ^ (2 : ℕ) ≤ τ ^ (2 : ℕ) := by
    nlinarith
  have hfrac_le :
      s / (1 + s + s ^ (2 : ℕ)) ≤ τ / (1 + τ + τ ^ (2 : ℕ)) := by
    field_simp [hden_s_pos.ne', hden_τ_pos.ne']
    nlinarith
  have hbracket_le :
      1 + s + s / (1 + s + s ^ (2 : ℕ)) ≤
        1 + τ + τ / (1 + τ + τ ^ (2 : ℕ)) := by
    linarith
  have hbracket_nonneg :
      0 ≤ 1 + τ + τ / (1 + τ + τ ^ (2 : ℕ)) := by
    positivity
  have hmain :
      s ^ (2 : ℕ) * (1 + s + s / (1 + s + s ^ (2 : ℕ))) ≤
        τ ^ (2 : ℕ) * (1 + τ + τ / (1 + τ + τ ^ (2 : ℕ))) := by
    calc
      s ^ (2 : ℕ) * (1 + s + s / (1 + s + s ^ (2 : ℕ))) ≤
          s ^ (2 : ℕ) * (1 + τ + τ / (1 + τ + τ ^ (2 : ℕ))) := by
            gcongr
      _ ≤ τ ^ (2 : ℕ) * (1 + τ + τ / (1 + τ + τ ^ (2 : ℕ))) := by
            gcongr
  have hrewrite :
      ((Mf : ℝ) * δ ^ (2 : ℕ)) *
          (1 + (Mf : ℝ) * δ +
            ((Mf : ℝ) * δ) /
              (1 + (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ))) =
        (s ^ (2 : ℕ) * (1 + s + s / (1 + s + s ^ (2 : ℕ)))) / (Mf : ℝ) := by
    -- Rewrite the coefficient in terms of the scaled decrement `s = M_f δ`.
    dsimp [s]
    field_simp [hMf_pos.ne']
  rw [hrewrite, pathFollowingCenteringBeta_def]
  exact div_le_div_of_nonneg_right hmain (le_of_lt hMf_pos)


/-- Helper for Lemma 5.2.2: under the cubic smallness condition, the intermediate Newton next
point stays in `dom`. -/
private theorem intermediateNewtonNextPoint_mem_of_smallness
    {dom : Set E} {Mf : NNRealˣ} {F : E → ℝ}
    [IsSelfConcordantOnWith dom (Mf : NNReal) F] [HasPositiveDefiniteHessianOn dom F]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension dom F))]
    {x : E} (hx : x ∈ dom) (hH : (hessian F x).det ≠ 0)
    (hsmall :
      let δ := ndec(F, x, (Mf : NNReal), hx, hH)
      (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ) +
        (Mf : ℝ) ^ (3 : ℕ) * δ ^ (3 : ℕ) ≤ 1) :
    let xPlus := selfConcordantNewtonNextPoint F (Mf : NNReal) .intermediate x hx hH
    xPlus ∈ dom := by
  obtain ⟨hxPlus, _⟩ :=
    selfConcordantNewton_mem_and_decrement_bounds_intermediate (Mf := Mf) (f := F) hx hsmall
  exact hxPlus

/-- Under the hypotheses of Lemma 5.2.2, the updated point produced by `pathFollowingUpdate`
belongs to `dom`; this is derived from the canonical intermediate Newton step for
`ψ(t₊; ·)`, not taken as primitive path-following data. -/
theorem pathFollowingUpdate_snd_mem
    [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]
    (y0 : dom) (t : Set.Icc (0 : ℝ) 1) {y : E} (hy : y ∈ dom) {τ gamma : ℝ}
    (hObjectiveNorm :
      0 < HessianDualLocalNorm.ofPosDefMem f hy ((toDual ℝ E) (∇ f (y0 : E))))
    (htau : τ ≤ 1 / 2)
    (hcenter : satisfies_approximate_centering_condition f y0 t y hy Mf
      (pathFollowingCenteringBeta τ))
    (hgamma : |gamma| ≤ pathFollowingGammaRadius τ) :
    (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).2 ∈ dom := by
  letI := selfConcordant_contDiffAt_two (dom := dom) (f := f) (M := (Mf : NNReal))
  let tPlus := (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).1
  let ψ := auxiliaryCentralPathObjective f y0 tPlus
  have hH : (hessian ψ y).det ≠ 0 := by
    simpa [ψ] using auxiliaryCentralPathObjective_hessian_det_ne_zero f (Mf : NNReal) y0 tPlus hy
  let δ := ndec(ψ, y, (Mf : NNReal), hy, hH)
  have hδ_eq : δ = λ[ψ; y | hy] := by
    simpa [δ] using
      (auxiliaryCentralPathObjective_ndec_eq_centeringDecrement y0 tPlus hy hH)
  have hδ_nonneg : 0 ≤ δ := NewtonDecrement.ofDetNeZero_nonneg (Mf : NNReal) ψ hy hH
  have hcenter_old :
      λ[auxiliaryCentralPathObjective f y0 t; y | hy] ≤
        pathFollowingCenteringBeta τ / (Mf : ℝ) := by
    exact (satisfies_approximate_centering_condition_iff f y0 t y hy Mf
      (pathFollowingCenteringBeta τ)).1 hcenter
  have hδ_le_shifted :
      δ ≤ pathFollowingCenteringBeta τ / (Mf : ℝ) +
        |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := by
    rw [hδ_eq]
    calc
      λ[ψ; y | hy] ≤ λ[auxiliaryCentralPathObjective f y0 (t : ℝ); y | hy] +
          |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := by
            have hshift_raw :
                λ[auxiliaryCentralPathObjective f y0 tPlus; y | hy] ≤
                  λ[auxiliaryCentralPathObjective f y0 (t : ℝ); y | hy] +
                    |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy :=
              auxiliaryCentralPathObjective_decrement_le_add_objectiveNorm_mul_abs_sub
                y0 hy (t : ℝ) tPlus
            simpa [ψ, tPlus] using hshift_raw
      _ ≤ pathFollowingCenteringBeta τ / (Mf : ℝ) +
          |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := by
            gcongr
  have hMf_pos : 0 < (Mf : ℝ) := by
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hstep_eq :
      |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy =
        |gamma| / (Mf : ℝ) := by
    dsimp [tPlus]
    rw [pathFollowingUpdate_fst]
    have hObjectiveNorm_nonneg : 0 ≤ pathFollowingObjectiveNorm f y0 y hy := le_of_lt hObjectiveNorm
    calc
      |(t : ℝ) - gamma / ((Mf : ℝ) * pathFollowingObjectiveNorm f y0 y hy) - (t : ℝ)| *
          pathFollowingObjectiveNorm f y0 y hy =
          |(-gamma) / ((Mf : ℝ) * pathFollowingObjectiveNorm f y0 y hy)| *
            pathFollowingObjectiveNorm f y0 y hy := by
              congr 1
              ring
      _ = (|gamma| / ((Mf : ℝ) * pathFollowingObjectiveNorm f y0 y hy)) *
            pathFollowingObjectiveNorm f y0 y hy := by
              rw [abs_div, abs_neg, abs_mul, abs_of_pos hMf_pos,
                abs_of_nonneg hObjectiveNorm_nonneg]
      _ = |gamma| / (Mf : ℝ) := by
              field_simp [hMf_pos.ne', hObjectiveNorm.ne']
  have hδ_le_tau_div :
      δ ≤ τ / (Mf : ℝ) := by
    calc
      δ ≤ pathFollowingCenteringBeta τ / (Mf : ℝ) +
          |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := hδ_le_shifted
      _ = pathFollowingCenteringBeta τ / (Mf : ℝ) + |gamma| / (Mf : ℝ) := by
            rw [hstep_eq]
      _ ≤ τ / (Mf : ℝ) := by
            have hsum :
                pathFollowingCenteringBeta τ + |gamma| ≤ τ := by
              calc
                pathFollowingCenteringBeta τ + |gamma| ≤
                    pathFollowingCenteringBeta τ + pathFollowingGammaRadius τ := by
                      gcongr
                _ = τ := by
                      simp [pathFollowingGammaRadius]
            simpa [add_div] using
              (div_le_div_of_nonneg_right hsum (le_of_lt hMf_pos))
  have hscaled : (Mf : ℝ) * δ ≤ τ := by
    simpa [mul_comm] using (le_div_iff₀ hMf_pos).mp hδ_le_tau_div
  have hsmall :
      let δ := ndec(ψ, y, (Mf : NNReal), hy, hH)
      (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ) +
        (Mf : ℝ) ^ (3 : ℕ) * δ ^ (3 : ℕ) ≤ 1 := by
    simpa [δ] using
      pathFollowingIntermediateSmallness_of_scaled_le_half hδ_nonneg hscaled htau
  rw [pathFollowingUpdate_snd]
  simpa [tPlus, ψ] using
    (intermediateNewtonNextPoint_mem_of_smallness hy hH hsmall)

/-- The intermediate decrement estimate is the first inequality in Theorem 5.2.2.
The determinant witnesses agree by proof irrelevance. -/
private theorem intermediateNewtonDecrement_explicitBound
    {F : E → ℝ} [IsSelfConcordantOnWith dom (Mf : NNReal) F]
    [HasPositiveDefiniteHessianOn dom F]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension dom F))]
    {x : E} (hx : x ∈ dom) (hH : (hessian F x).det ≠ 0)
    (hsmall :
      let δ := ndec(F, x, (Mf : NNReal), hx, hH)
      (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ) +
        (Mf : ℝ) ^ (3 : ℕ) * δ ^ (3 : ℕ) ≤ 1)
    (hHPlus :
      let xPlus := selfConcordantNewtonNextPoint F (Mf : NNReal) .intermediate x hx hH
      (hessian F xPlus).det ≠ 0) :
    let δ := ndec(F, x, (Mf : NNReal), hx, hH)
    let xPlus := selfConcordantNewtonNextPoint F (Mf : NNReal) .intermediate x hx hH
    let hxPlus := intermediateNewtonNextPoint_mem_of_smallness hx hH hsmall
    ndec(F, xPlus, (Mf : NNReal), hxPlus, hHPlus) ≤
      ((Mf : ℝ) * δ ^ (2 : ℕ)) *
        (1 + (Mf : ℝ) * δ +
          ((Mf : ℝ) * δ) / (1 + (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ))) := by
  obtain ⟨hxPlus, he, _⟩ :=
    selfConcordantNewton_mem_and_decrement_bounds_intermediate (Mf := Mf) (f := F) hx hsmall
  exact he

-- Proof sketch: let `λ = ‖∇f(y) - t ∇f(y₀)‖*_y`, `λ₁ = ‖∇f(y) - t₊ ∇f(y₀)‖*_y`, and
-- `λ₊ = ‖∇f(y₊) - t₊ ∇f(y₀)‖*_{y₊}`. The assumption `hcenter` gives
-- `λ ≤ pathFollowingCenteringBeta τ / M_f`, while the path-parameter update and the bound on
-- `|γ|` imply `λ₁ ≤ τ / M_f`. Applying the intermediate-step decrement estimate `(5.2.8)` to the
-- tilted objective then yields
-- `λ₊ ≤ pathFollowingCenteringBeta τ / M_f`, which is exactly the same approximate-centering
-- condition at `(t₊, y₊)`.
/-- Lemma 5.2.2: if `(t, y)` satisfies the approximate centering condition `(5.2.13)` with
`β = τ² (1 + τ + τ / (1 + τ + τ²))` and `τ ≤ 1 / 2`, then the path-following update
`𝒫_γ(t, y)` also satisfies the same centering condition whenever its computed first coordinate
lies in `[0, 1]` and `|γ| ≤ τ - τ² (1 + τ + τ / (1 + τ + τ²))`. The updated point is read
through the canonical intermediate Newton owner for the tilted objective `ψ(t₊; ·)`, so its
domain membership is derived rather than assumed separately. -/
theorem pathFollowingUpdate_preserves_approximate_centering_condition
    [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]
    (y0 : dom) (t : Set.Icc (0 : ℝ) 1) {y : E} (hy : y ∈ dom) {τ gamma : ℝ}
    (hObjectiveNorm :
      0 < HessianDualLocalNorm.ofPosDefMem f hy ((toDual ℝ E) (∇ f (y0 : E))))
    (htau : τ ≤ 1 / 2)
    (hcenter : satisfies_approximate_centering_condition f y0 t y hy Mf
      (pathFollowingCenteringBeta τ))
    (hgamma : |gamma| ≤ pathFollowingGammaRadius τ) :
    satisfies_approximate_centering_condition f y0
      (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).1
      (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).2
      (pathFollowingUpdate_snd_mem y0 t hy hObjectiveNorm htau hcenter hgamma) Mf
      (pathFollowingCenteringBeta τ) := by
  letI := selfConcordant_contDiffAt_two (dom := dom) (f := f) (M := (Mf : NNReal))
  let tPlus := (𝒫[f; Mf; y0 | hy; hObjectiveNorm; gamma](t, y)).1
  let ψ := auxiliaryCentralPathObjective f y0 tPlus
  let δ := λ[ψ; y | hy]
  have hMf_pos : 0 < (Mf : ℝ) := by
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hH : (hessian ψ y).det ≠ 0 := by
    simpa [ψ] using auxiliaryCentralPathObjective_hessian_det_ne_zero f (Mf : NNReal) y0 tPlus hy
  have hδ_nonneg : 0 ≤ δ := by
    have hδ_eq :
        δ = ndec(ψ, y, (Mf : NNReal), hy, hH) := by
      symm
      simpa [δ, ψ] using auxiliaryCentralPathObjective_ndec_eq_centeringDecrement y0 tPlus hy hH
    rw [hδ_eq]
    exact NewtonDecrement.ofDetNeZero_nonneg (Mf : NNReal) ψ hy hH
  have hcenter_old :
      λ[auxiliaryCentralPathObjective f y0 t; y | hy] ≤
        pathFollowingCenteringBeta τ / (Mf : ℝ) := by
    exact (satisfies_approximate_centering_condition_iff f y0 t y hy Mf
      (pathFollowingCenteringBeta τ)).1 hcenter
  have hδ_le_shifted :
      δ ≤ pathFollowingCenteringBeta τ / (Mf : ℝ) +
        |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := by
    calc
      δ ≤ λ[auxiliaryCentralPathObjective f y0 (t : ℝ); y | hy] +
          |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := by
            have hshift_raw :
                λ[auxiliaryCentralPathObjective f y0 tPlus; y | hy] ≤
                  λ[auxiliaryCentralPathObjective f y0 (t : ℝ); y | hy] +
                    |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy :=
              auxiliaryCentralPathObjective_decrement_le_add_objectiveNorm_mul_abs_sub
                y0 hy (t : ℝ) tPlus
            simpa [δ, ψ, tPlus] using hshift_raw
      _ ≤ pathFollowingCenteringBeta τ / (Mf : ℝ) +
          |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := by
            gcongr
  have hstep_eq :
      |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy =
        |gamma| / (Mf : ℝ) := by
    dsimp [tPlus]
    rw [pathFollowingUpdate_fst]
    have hObjectiveNorm_nonneg : 0 ≤ pathFollowingObjectiveNorm f y0 y hy := le_of_lt hObjectiveNorm
    calc
      |(t : ℝ) - gamma / ((Mf : ℝ) * pathFollowingObjectiveNorm f y0 y hy) - (t : ℝ)| *
          pathFollowingObjectiveNorm f y0 y hy =
          |(-gamma) / ((Mf : ℝ) * pathFollowingObjectiveNorm f y0 y hy)| *
            pathFollowingObjectiveNorm f y0 y hy := by
              congr 1
              ring
      _ = (|gamma| / ((Mf : ℝ) * pathFollowingObjectiveNorm f y0 y hy)) *
            pathFollowingObjectiveNorm f y0 y hy := by
              rw [abs_div, abs_neg, abs_mul, abs_of_pos hMf_pos,
                abs_of_nonneg hObjectiveNorm_nonneg]
      _ = |gamma| / (Mf : ℝ) := by
              field_simp [hMf_pos.ne', hObjectiveNorm.ne']
  have hδ_le_tau_div :
      δ ≤ τ / (Mf : ℝ) := by
    calc
      δ ≤ pathFollowingCenteringBeta τ / (Mf : ℝ) +
          |tPlus - (t : ℝ)| * pathFollowingObjectiveNorm f y0 y hy := hδ_le_shifted
      _ = pathFollowingCenteringBeta τ / (Mf : ℝ) + |gamma| / (Mf : ℝ) := by
            rw [hstep_eq]
      _ ≤ τ / (Mf : ℝ) := by
            have hsum :
                pathFollowingCenteringBeta τ + |gamma| ≤ τ := by
              calc
                pathFollowingCenteringBeta τ + |gamma| ≤
                    pathFollowingCenteringBeta τ + pathFollowingGammaRadius τ := by
                      gcongr
                _ = τ := by
                      simp [pathFollowingGammaRadius]
            simpa [add_div] using
              (div_le_div_of_nonneg_right hsum (le_of_lt hMf_pos))
  have hscaled : (Mf : ℝ) * δ ≤ τ := by
    simpa [mul_comm] using (le_div_iff₀ hMf_pos).mp hδ_le_tau_div
  have hsmall :
      (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ) +
        (Mf : ℝ) ^ (3 : ℕ) * δ ^ (3 : ℕ) ≤ 1 :=
    pathFollowingIntermediateSmallness_of_scaled_le_half hδ_nonneg hscaled htau
  let yPlus := selfConcordantNewtonNextPoint ψ (Mf : NNReal) .intermediate y hy hH
  let hyPlus : yPlus ∈ dom :=
    intermediateNewtonNextPoint_mem_of_smallness hy hH hsmall
  have hHPlus :
      (hessian ψ yPlus).det ≠ 0 := by
    simpa [ψ, yPlus] using
      auxiliaryCentralPathObjective_hessian_det_ne_zero f (Mf : NNReal) y0 tPlus hyPlus
  rw [satisfies_approximate_centering_condition_iff]
  have hHPlus_input :
      let xPlus := selfConcordantNewtonNextPoint ψ (Mf : NNReal) .intermediate y hy hH
      (hessian ψ xPlus).det ≠ 0 := by
    simpa [yPlus] using hHPlus
  have hendpoint :
      λ[ψ; yPlus | hyPlus] ≤
        ((Mf : ℝ) * δ ^ (2 : ℕ)) *
          (1 + (Mf : ℝ) * δ +
            ((Mf : ℝ) * δ) /
              (1 + (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ))) := by
    -- Rewrite the endpoint decrement into `ndec` so the intermediate-step estimate applies.
    have hndec_eq :
        ndec(ψ, yPlus, (Mf : NNReal), hyPlus, hHPlus) = λ[ψ; yPlus | hyPlus] := by
      simpa [ψ, yPlus] using auxiliaryCentralPathObjective_ndec_eq_centeringDecrement y0 tPlus hyPlus hHPlus
    rw [← hndec_eq]
    have hendpoint_raw :
        ndec(ψ, yPlus, (Mf : NNReal), hyPlus, hHPlus) ≤
          ((Mf : ℝ) * δ ^ (2 : ℕ)) *
            (1 + (Mf : ℝ) * δ +
              ((Mf : ℝ) * δ) /
                (1 + (Mf : ℝ) * δ + (Mf : ℝ) ^ (2 : ℕ) * δ ^ (2 : ℕ))) :=
      by
        let _ : IsSelfConcordantOnWith dom (Mf : NNReal) ψ := inferInstance
        let _ : HasPositiveDefiniteHessianOn dom ψ := inferInstance
        exact intermediateNewtonDecrement_explicitBound hy hH hsmall hHPlus_input
    simpa [δ, yPlus, hyPlus] using hendpoint_raw
  simpa [tPlus, ψ, yPlus, pathFollowingUpdate_snd] using
    (le_trans hendpoint <|
      pathFollowingExplicitIntermediateBound_le_centeringBeta_div hδ_nonneg hscaled htau)

end
