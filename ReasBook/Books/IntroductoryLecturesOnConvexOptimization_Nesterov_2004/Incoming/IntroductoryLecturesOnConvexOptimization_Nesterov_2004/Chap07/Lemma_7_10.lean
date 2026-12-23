/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_1_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Proposition_7_28

/-! # The local upper estimate (7.3.5)

On the active domain the maximum gives a variational inequality, even
if the maximizer is a boundary point of the outer constraint. The lower
model holds along the entire chord from the maximizer to a competitor.
-/

open scoped ConstrainedArgmin Topology Gradient WithTopConvexAnalysis HessianDualLocalNorm
  HessianLocalNorm SelfConcordantAuxiliaryFunction

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section

variable (hatP Q : Set E) (F : E → ℝ) (x0 : E) (β : {β : ℝ // 0 < β})

/-- Helper: an active maximizer belongs to `interior Q` once `hatP` is contained in
`interior Q`. -/
private theorem argmaxBeta_mem_interior_of_subset
    {s : StrongDual ℝ E} {x : E}
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q) :
    x ∈ interior Q := by
  -- Expand the argmax owner once to recover the feasible-set membership of `x`.
  rw [Argmaxβ, mem_smoothedPrimalObjectiveArgmax_iff] at hx_argmax
  exact hhatP_int hx_argmax.1

/-- Pointwise Chapter 5 dual local norm at an active maximizer `x`, read through the derived
interior membership of `x`, self-concordant Hessian positivity at `x`, and an explicit
determinant witness for `hessian F x`. -/
abbrev supportFunctionApproximationDualLocalNormAt
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (hx_det : (hessian F x).det ≠ 0)
    (g : StrongDual ℝ E) : ℝ :=
  let hx_int : x ∈ interior Q := argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int
  let hPos : (hessian F x).IsPositive :=
    (inferInstance : IsStandardSelfConcordantOn (interior Q) F).hessian_isPositive hx_int
  HessianDualLocalNorm.ofDetNeZero F x hPos hx_det g

/-- Rewriting the local perturbation norm recovers the Chapter 5 determinant-witness dual local
norm owner at the active maximizer `x`. -/
theorem supportFunctionApproximationDualLocalNormAt_eq_ofPosDefMem
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (hx_det : (hessian F x).det ≠ 0)
    (g : StrongDual ℝ E) :
    supportFunctionApproximationDualLocalNormAt hatP Q F β hx_argmax hhatP_int hx_det g =
      HessianDualLocalNorm.ofDetNeZero F x
        ((inferInstance : IsStandardSelfConcordantOn (interior Q) F).hessian_isPositive
          (argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int))
        hx_det g := by
  simp [supportFunctionApproximationDualLocalNormAt]

/-- Source-facing perturbation condition `‖g‖_x^* < β` at an active maximizer `x`. Internally the
Chapter 5 dual local norm is read through some determinant witness for `hessian F x`, but that
witness is kept off the labeled Lemma 7.10 surface. -/
def supportFunctionApproximationDualLocalNormLt
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (g : StrongDual ℝ E) : Prop :=
  ∃ hx_det : (hessian F x).det ≠ 0,
    supportFunctionApproximationDualLocalNormAt hatP Q F β hx_argmax hhatP_int hx_det g < (β : ℝ)

/-- Expanding `supportFunctionApproximationDualLocalNormLt` recovers the underlying
determinant-witness perturbation condition. -/
theorem supportFunctionApproximationDualLocalNormLt_iff
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (g : StrongDual ℝ E) :
    supportFunctionApproximationDualLocalNormLt hatP Q F β hx_argmax hhatP_int g ↔
      ∃ hx_det : (hessian F x).det ≠ 0,
        supportFunctionApproximationDualLocalNormAt
            hatP Q F β hx_argmax hhatP_int hx_det g <
          (β : ℝ) := by
  -- This is exactly the defining existential hidden by the source-facing predicate.
  rfl

/-- Source-facing `ω_*` remainder term at an active maximizer `x`. -/
abbrev supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (hx_det : (hessian F x).det ≠ 0)
    (g : StrongDual ℝ E)
    (hg :
      supportFunctionApproximationDualLocalNormAt hatP Q F β hx_argmax hhatP_int hx_det g <
        (β : ℝ)) :
    ℝ :=
  (β : ℝ) *
    ω_* (selfConcordantOmegaStarArg (1 : NNReal)
      (supportFunctionApproximationDualLocalNormAt
        hatP Q F β hx_argmax hhatP_int hx_det g / (β : ℝ))
      (by
        simpa [one_mul] using
          (div_lt_iff₀ β.2).2
            (show
                supportFunctionApproximationDualLocalNormAt
                    hatP Q F β hx_argmax hhatP_int hx_det g <
                  1 * (β : ℝ) by
              simpa using hg)))

/-- Source-facing `ω_*` remainder term in Lemma 7.10 for an admissible perturbation `g`, i.e. one
with `‖g‖_x^* < β` encoded by `supportFunctionApproximationDualLocalNormLt`. The determinant
witness needed by the Chapter 5 local-norm reader is hidden inside `hg`. -/
abbrev supportFunctionApproximationOmegaStarUpperTerm
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (g : StrongDual ℝ E)
    (hg : supportFunctionApproximationDualLocalNormLt hatP Q F β hx_argmax hhatP_int g) :
    ℝ :=
  let hx_det : (hessian F x).det ≠ 0 := Classical.choose hg
  let hg_det :
      supportFunctionApproximationDualLocalNormAt
          hatP Q F β hx_argmax hhatP_int hx_det g <
        (β : ℝ) := Classical.choose_spec hg
  supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
    hatP Q F β hx_argmax hhatP_int hx_det g hg_det

/-- Rewriting the `ω_*` remainder matches the Chapter 5 upper-model term evaluated at the same
active maximizer `x`. -/
theorem supportFunctionApproximationOmegaStarUpperTermOfDetNeZero_eq_ofPosDefMem
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (hx_det : (hessian F x).det ≠ 0)
    (g : StrongDual ℝ E)
    (hg :
      supportFunctionApproximationDualLocalNormAt hatP Q F β hx_argmax hhatP_int hx_det g <
        (β : ℝ)) :
    supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
        hatP Q F β hx_argmax hhatP_int hx_det g hg =
      (β : ℝ) *
        ω_* (selfConcordantOmegaStarArg (1 : NNReal)
          (HessianDualLocalNorm.ofDetNeZero F x
            ((inferInstance : IsStandardSelfConcordantOn (interior Q) F).hessian_isPositive
              (argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int))
            hx_det g / (β : ℝ))
          (by
            let hx_int : x ∈ interior Q :=
              argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int
            let hPos : (hessian F x).IsPositive :=
              (inferInstance : IsStandardSelfConcordantOn (interior Q) F).hessian_isPositive hx_int
            have hg' :
                HessianDualLocalNorm.ofDetNeZero F x hPos hx_det g <
                  (β : ℝ) := by
              simpa [supportFunctionApproximationDualLocalNormAt_eq_ofPosDefMem
                hatP Q F β hx_argmax hhatP_int hx_det g, hx_int, hPos]
                using hg
            simpa [one_mul, hx_int] using
              (div_lt_iff₀ β.2).2
                (show HessianDualLocalNorm.ofDetNeZero F x hPos hx_det g < 1 * (β : ℝ) by
                  simpa using hg'))) := by
  simp [supportFunctionApproximationOmegaStarUpperTermOfDetNeZero,
    supportFunctionApproximationDualLocalNormAt_eq_ofPosDefMem
      hatP Q F β hx_argmax hhatP_int hx_det g]

/-- If the perturbation condition is witnessed by a specific determinant proof, the source-facing
`ω_*` remainder owner rewrites to the corresponding explicit Chapter 5 determinant-witness term. -/
theorem supportFunctionApproximationOmegaStarUpperTerm_eq_of_detNeZero
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (g : StrongDual ℝ E)
    (hx_det : (hessian F x).det ≠ 0)
    (hg :
      supportFunctionApproximationDualLocalNormAt hatP Q F β hx_argmax hhatP_int hx_det g <
        (β : ℝ)) :
    supportFunctionApproximationOmegaStarUpperTerm
        hatP Q F β hx_argmax hhatP_int g ⟨hx_det, hg⟩ =
      supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
        hatP Q F β hx_argmax hhatP_int hx_det g hg := by
  classical
  -- Unfold the hidden witness owner and simplify the chosen determinant witness.
  simp [supportFunctionApproximationOmegaStarUpperTerm]

private theorem supportFunctionApproximationPerturbationPairing_le_ofDetNeZero
    {s g : StrongDual ℝ E} {x y : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hhatP_int : hatP ⊆ interior Q)
    (hx_det : (hessian F x).det ≠ 0) :
    g (y - x) ≤
      supportFunctionApproximationDualLocalNormAt
          hatP Q F β hx_argmax hhatP_int hx_det g *
        ‖y - x‖[F; x] := by
  let hx_int : x ∈ interior Q :=
    argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int
  let hPos : (hessian F x).IsPositive :=
    (inferInstance : IsStandardSelfConcordantOn (interior Q) F).hessian_isPositive hx_int
  have habs :
      |inner ℝ ((InnerProductSpace.toDual ℝ E).symm g) (y - x)| ≤
        HessianDualLocalNorm.ofDetNeZero F x hPos hx_det g * ‖y - x‖[F; x] := by
    -- Apply the Chapter 5 dual/local Cauchy inequality at the active point `x`.
    simpa using
      abs_inner_le_hessianDualLocalNorm_mul_hessianLocalNorm_of_detNeZero
        (F := F)
        (x := x)
        (v := (InnerProductSpace.toDual ℝ E).symm g)
        (z := y - x)
        hPos
        hx_det
  have hpair :
      inner ℝ ((InnerProductSpace.toDual ℝ E).symm g) (y - x) = g (y - x) := by
    -- Rewrite the Euclidean pairing back to the dual evaluation spelling used in Lemma 7.10.
    simp
  have hbound :
      |g (y - x)| ≤
        supportFunctionApproximationDualLocalNormAt
            hatP Q F β hx_argmax hhatP_int hx_det g *
          ‖y - x‖[F; x] := by
    -- Replace the determinant-witness norm reader by the source-facing local norm abbreviation.
    simpa [supportFunctionApproximationDualLocalNormAt, hx_int, hPos, hpair] using habs
  -- Drop the absolute value to keep only the upper bound needed by the omega-side route.
  exact le_trans (le_abs_self _) hbound

private theorem supportFunctionApproximationFenchelEliminate_baseDistance_beta
    {r δ : ℝ}
    (hr : 0 ≤ r)
    (hδβ : δ < (β : ℝ)) :
    δ * r -
        (β : ℝ) *
          ω (selfConcordantOmegaArg (1 : NNReal) r (by
            simpa using neg_one_lt_selfConcordantUnit_of_nonneg hr)) ≤
      (β : ℝ) *
        ω_* (selfConcordantOmegaStarArg (1 : NNReal) (δ / (β : ℝ)) (by
          have hdiv : δ / (β : ℝ) < 1 := by
            simpa [one_mul] using (div_lt_one β.2).2 hδβ
          simpa [one_mul] using hdiv)) := by
  let tω : Set.Ioi (-1 : ℝ) :=
    selfConcordantOmegaArg (1 : NNReal) r (by
      simpa using neg_one_lt_selfConcordantUnit_of_nonneg hr)
  let τω : Set.Iio (1 : ℝ) :=
    selfConcordantOmegaStarArg (1 : NNReal) (δ / (β : ℝ)) (by
      have hdiv : δ / (β : ℝ) < 1 := by
        simpa [one_mul] using (div_lt_one β.2).2 hδβ
      simpa [one_mul] using hdiv)
  have hcore :
      ω tω + ω_* τω ≥ (δ / (β : ℝ)) * r := by
    -- Apply the unit-scale Fenchel inequality at `t = r` and `τ = δ / β`.
    have hdiv : δ / (β : ℝ) < 1 := by
      simpa [one_mul] using (div_lt_one β.2).2 hδβ
    simpa [tω, τω] using
      (selfConcordantOmega_add_selfConcordantOmegaStar_ge_mul
        (t := r) (τ := δ / (β : ℝ)) hr hdiv)
  have hscaled :
      (β : ℝ) * ((δ / (β : ℝ)) * r) ≤
        (β : ℝ) * (ω tω + ω_* τω) := by
    -- Scale the unit Fenchel inequality by the positive smoothing parameter `β`.
    exact mul_le_mul_of_nonneg_left hcore β.2.le
  have hrewrite :
      (β : ℝ) * ((δ / (β : ℝ)) * r) = δ * r := by
    field_simp [β.2.ne']
  -- Rearrange the scaled Fenchel inequality into the exact scalar closeout used in Lemma 7.10.
  linarith [hscaled, hrewrite]

/-- The constrained first-order condition (7.3.6). -/
theorem argmaxBeta_first_order
    {s : StrongDual ℝ E} {x y : E}
    [hs : IsStandardSelfConcordantOn (interior Q) F]
    (hx : x ∈ Argmaxβ hatP F β s)
    (hint : hatP ⊆ interior Q) (hcv : Convex ℝ hatP) (hy : y ∈ hatP) :
    s (y - x) ≤ (β : ℝ) * inner ℝ (∇ F x) (y - x) := by
  obtain ⟨hm, hmax⟩ := (argmaxBeta_iff_score hatP F β).mp hx
  have hopt : IsMaxOn (fun z => s z - (β : ℝ) * F z) hatP x := isMaxOn_iff.mpr hmax
  have hd : DifferentiableAt ℝ F x :=
    (hs.contDiffOn.differentiableOn (by decide) x (hint hm)).differentiableAt
      (isOpen_interior.mem_nhds (hint hm))
  have hg := s.hasFDerivAt.sub (hd.hasFDerivAt.const_smul (β : ℝ))
  have ho := hopt.localize.hasFDerivWithinAt_nonpos hg.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset hm hy))
  simpa [sub_nonpos, inner_gradient_left] using ho

/-- The estimate on the value function does not need a stationary tilt or an
unconstrained maximizer. -/
theorem supportFunctionApproximation_score_le
    {s g : StrongDual ℝ E} {x : E}
    [hs : IsStandardSelfConcordantOn (interior Q) F]
    (hx : x ∈ Argmaxβ hatP F β s)
    (hint : hatP ⊆ interior Q) (hcv : Convex ℝ hatP)
    (hdet : (hessian F x).det ≠ 0)
    (hg : supportFunctionApproximationDualLocalNormAt hatP Q F β hx hint hdet g < (β : ℝ)) :
    ∀ y ∈ hatP, (s + g) y - (β : ℝ) * F y ≤ s x - (β : ℝ) * F x + g x +
      supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
        hatP Q F β hx hint hdet g hg := by
  have hm := ((argmaxBeta_iff_score hatP F β).mp hx).1
  intro y hy
  have ho := argmaxBeta_first_order hatP Q F β hx hint hcv hy
  have ht := (hs.gradient_and_taylor_lower_bounds_of_mem one_ne_zero (hint hm) (hint hy)).2
  simp only [dif_neg one_ne_zero, NNReal.coe_one, one_pow, div_one, one_mul] at ht
  have hp := supportFunctionApproximationPerturbationPairing_le_ofDetNeZero
    hatP Q F β (g := g) (y := y) hx hint hdet
  have hω := supportFunctionApproximationFenchelEliminate_baseDistance_beta β
    (hessianLocalNorm_nonneg F x (y - x)) hg
  rw [map_sub] at hp ho
  rw [ContinuousLinearMap.add_apply]
  dsimp only [ supportFunctionApproximationOmegaStarUpperTermOfDetNeZero]
  linarith only [hp, ho, hω, mul_le_mul_of_nonneg_left ht β.2.le]

/-- The upper estimate after taking the supremum. -/
theorem supportFunctionApproximationUpperModelOfDetNeZero
    {s g : StrongDual ℝ E} {x : E}
    [hs : IsStandardSelfConcordantOn (interior Q) F]
    (hx : x ∈ Argmaxβ hatP F β s)
    (hint : hatP ⊆ interior Q) (hcv : Convex ℝ hatP)
    (hdet : (hessian F x).det ≠ 0)
    (hg : supportFunctionApproximationDualLocalNormAt hatP Q F β hx hint hdet g < (β : ℝ)) :
    Uβ hatP F x0 β (s + g) ≤ Uβ hatP F x0 β s + g (x - x0) +
      supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
        hatP Q F β hx hint hdet g hg := by
  let R := supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
      hatP Q F β hx hint hdet g hg
  have hm := ((argmaxBeta_iff_score hatP F β).mp hx).1
  have hbound := supportFunctionApproximation_score_le hatP Q F β hx hint hcv hdet hg
  have hsup := csSup_le ((show hatP.Nonempty from ⟨x, hm⟩).image
      (fun y => (s + g) y - (β : ℝ) * F y))
      (show ∀ v ∈ (fun y => (s + g) y - (β : ℝ) * F y) '' hatP,
        v ≤ s x - (β : ℝ) * F x + g x + R from by
          rintro _ ⟨y, hy, rfl⟩
          exact hbound y hy)
  rw [supportFunctionApproximation_value_eq_of_memArgmax hatP F x0 β hx,
    Uβ_apply, ContinuousLinearMap.add_apply, map_sub, map_sub]
  dsimp only [R] at hsup
  linarith only [hsup]

/-- The derivative part of Lemma 7.10, independent of the perturbation bound. -/
theorem smoothSupportFunctionApproximation_hasFDerivAt_of_fixedArgmax
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hx_unique : ∀ u : E, u ∈ Argmaxβ hatP F β s → u = x)
    (hhatP_int : hatP ⊆ interior Q) (hcv : Convex ℝ hatP) (hlc : IsLocallyClosed hatP) :
    HasFDerivAt (Uβ hatP F x0 β)
      (ContinuousLinearMap.apply ℝ ℝ (x - x0)) s := by
  have hs := (inferInstance : IsStandardSelfConcordantOn (interior Q) F)
  exact supportFunctionApproximation_hasFDerivAt_at_unique hatP F x0 β
    (hs.convexOn.subset hhatP_int hcv)
    (hs.contDiffOn.continuousOn.mono hhatP_int) hlc hx_argmax hx_unique

/-- The upper estimate with an explicit determinant witness. -/
theorem smoothSupportFunctionApproximation_hasFDerivAt_and_omegaStar_upper_bound_of_detNeZero
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hx_unique : ∀ u : E, u ∈ Argmaxβ hatP F β s → u = x)
    (hhatP_int : hatP ⊆ interior Q)
    (hcv : Convex ℝ hatP) (hlc : IsLocallyClosed hatP)
    (hx_det : (hessian F x).det ≠ 0) :
    HasFDerivAt (Uβ hatP F x0 β)
      (ContinuousLinearMap.apply ℝ ℝ (x - x0)) s ∧
      ∀ g : StrongDual ℝ E,
      ∀ hg :
        supportFunctionApproximationDualLocalNormAt
            hatP Q F β hx_argmax hhatP_int hx_det g <
          (β : ℝ),
      Uβ hatP F x0 β (s + g) ≤
        Uβ hatP F x0 β s +
          g (x - x0) +
            supportFunctionApproximationOmegaStarUpperTermOfDetNeZero
              hatP Q F β hx_argmax hhatP_int hx_det g hg := by
  constructor
  · -- The differentiability component is the determinant-free fixed-argmax bridge isolated above.
    exact
      smoothSupportFunctionApproximation_hasFDerivAt_of_fixedArgmax
        hatP Q F x0 β hx_argmax hx_unique hhatP_int hcv hlc
  · intro g hg
    exact supportFunctionApproximationUpperModelOfDetNeZero hatP Q F x0 β
      hx_argmax hhatP_int hcv hx_det hg

/-- Invertible-Hessian form of (7.3.5). -/
theorem smoothSupportFunctionApproximation_hasFDerivAt_and_omegaStar_upper_bound_of_isInvertible
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hx_unique : ∀ u : E, u ∈ Argmaxβ hatP F β s → u = x)
    (hhatP_int : hatP ⊆ interior Q)
    (hcv : Convex ℝ hatP) (hlc : IsLocallyClosed hatP)
    (hx_inv : (hessian F x).IsInvertible) :
    let hx_int : x ∈ interior Q := argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int
    let hx_pos : (hessian F x).IsPositive :=
      (inferInstance : IsStandardSelfConcordantOn (interior Q) F).hessian_isPositive hx_int
    HasFDerivAt (Uβ hatP F x0 β)
      (ContinuousLinearMap.apply ℝ ℝ (x - x0)) s ∧
      ∀ g : StrongDual ℝ E,
      ∀ hg : ‖g‖*[F; x | hx_pos; hx_inv] < (β : ℝ),
      Uβ hatP F x0 β (s + g) ≤
        Uβ hatP F x0 β s +
          g (x - x0) +
            (β : ℝ) *
              ω_* (selfConcordantOmegaStarArg (1 : NNReal)
                (‖g‖*[F; x | hx_pos; hx_inv] / (β : ℝ))
                (by
                  simpa [one_mul] using
                    (div_lt_iff₀ β.2).2
                      (show ‖g‖*[F; x | hx_pos; hx_inv] < 1 * (β : ℝ) by
                        simpa using hg))) := by
  let hx_int : x ∈ interior Q :=
    argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int
  let hx_pos : (hessian F x).IsPositive :=
    (inferInstance : IsStandardSelfConcordantOn (interior Q) F).hessian_isPositive hx_int
  have hx_det : (hessian F x).det ≠ 0 := by
    -- Read determinant nondegeneracy from the explicit invertibility witness.
    rcases hx_inv with ⟨e, he⟩
    have hdet_e : (e : E →L[ℝ] E).det ≠ 0 := by
      simpa using! (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
    simpa [he] using hdet_e
  have hbase :=
    smoothSupportFunctionApproximation_hasFDerivAt_and_omegaStar_upper_bound_of_detNeZero
      hatP Q F x0 β hx_argmax hx_unique hhatP_int hcv hlc hx_det
  -- Transport the determinant-witness theorem to the explicit invertibility reader.
  dsimp [hx_int, hx_pos]
  constructor
  · exact hbase.1
  · intro g hg
    have hg_det :
        supportFunctionApproximationDualLocalNormAt
            hatP Q F β hx_argmax hhatP_int hx_det g <
          (β : ℝ) := by
      -- Rewrite the source-facing norm condition to the determinant-witness owner.
      simpa [supportFunctionApproximationDualLocalNormAt_eq_ofPosDefMem
        hatP Q F β hx_argmax hhatP_int hx_det g, HessianDualLocalNorm.ofDetNeZero,
        dualLocalNorm_def, hx_int, hx_pos] using hg
    have hineq := hbase.2 g hg_det
    -- Rewrite only the Chapter 5 remainder term, keeping the main inequality unchanged.
    simpa [supportFunctionApproximationOmegaStarUpperTermOfDetNeZero_eq_ofPosDefMem
      hatP Q F β hx_argmax hhatP_int hx_det g hg_det,
      HessianDualLocalNorm.ofDetNeZero, dualLocalNorm_def, hx_int, hx_pos] using hineq
/-- Positive definite Hessian form of (7.3.5). -/
theorem smoothSupportFunctionApproximation_hasFDerivAt_and_omegaStar_upper_bound_of_posDefMem
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    [HasPositiveDefiniteHessianOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hx_unique : ∀ u : E, u ∈ Argmaxβ hatP F β s → u = x)
    (hhatP_int : hatP ⊆ interior Q)
    (hcv : Convex ℝ hatP) (hlc : IsLocallyClosed hatP) :
    let hx_int : x ∈ interior Q := argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int
    HasFDerivAt (Uβ hatP F x0 β)
      (ContinuousLinearMap.apply ℝ ℝ (x - x0)) s ∧
      ∀ g : StrongDual ℝ E,
      ∀ hg : HessianDualLocalNorm.ofPosDefMem F hx_int g < (β : ℝ),
      Uβ hatP F x0 β (s + g) ≤
        Uβ hatP F x0 β s +
          g (x - x0) +
            (β : ℝ) *
              ω_* (selfConcordantOmegaStarArg (1 : NNReal)
                (HessianDualLocalNorm.ofPosDefMem F hx_int g / (β : ℝ))
                (by
                  simpa [one_mul] using
                    (div_lt_iff₀ β.2).2
                      (show HessianDualLocalNorm.ofPosDefMem F hx_int g < 1 * (β : ℝ) by
                        simpa using hg))) := by
  let hx_int : x ∈ interior Q :=
    argmaxBeta_mem_interior_of_subset hatP Q F β hx_argmax hhatP_int
  let hx_det : (hessian F x).det ≠ 0 :=
    HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem hx_int
  have hbase :=
    smoothSupportFunctionApproximation_hasFDerivAt_and_omegaStar_upper_bound_of_detNeZero
      hatP Q F x0 β hx_argmax hx_unique hhatP_int hcv hlc hx_det
  -- Transport the determinant-witness theorem to the canonical positive-definite domain reader.
  dsimp [hx_int]
  constructor
  · exact hbase.1
  · intro g hg
    have hg_det :
        supportFunctionApproximationDualLocalNormAt
            hatP Q F β hx_argmax hhatP_int hx_det g <
          (β : ℝ) := by
      -- Replace the domain-level norm reader by the determinant-witness reader at `x`.
      simpa [supportFunctionApproximationDualLocalNormAt_eq_ofPosDefMem
        hatP Q F β hx_argmax hhatP_int hx_det g, HessianDualLocalNorm.ofPosDefMem,
        HessianDualLocalNorm.ofDetNeZero, dualLocalNorm_def] using hg
    have hineq := hbase.2 g hg_det
    -- Rewrite the determinant-witness remainder back to the domain-level reader.
    simpa [supportFunctionApproximationOmegaStarUpperTermOfDetNeZero_eq_ofPosDefMem
      hatP Q F β hx_argmax hhatP_int hx_det g hg_det, HessianDualLocalNorm.ofPosDefMem,
      HessianDualLocalNorm.ofDetNeZero, dualLocalNorm_def] using hineq

/-- Lemma 7.10 (7.3.5). The active domain is convex and locally closed,
as for the intersection of a closed convex constraint with an open barrier domain. -/
theorem smoothSupportFunctionApproximation_hasFDerivAt_and_omegaStar_upper_bound
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hx_unique : ∀ u : E, u ∈ Argmaxβ hatP F β s → u = x)
    (hhatP_int : hatP ⊆ interior Q)
    (hcv : Convex ℝ hatP) (hlc : IsLocallyClosed hatP) :
    HasFDerivAt (Uβ hatP F x0 β)
      (ContinuousLinearMap.apply ℝ ℝ (x - x0)) s ∧
      ∀ g : StrongDual ℝ E,
      ∀ hg : supportFunctionApproximationDualLocalNormLt hatP Q F β hx_argmax hhatP_int g,
      Uβ hatP F x0 β (s + g) ≤
      Uβ hatP F x0 β s +
          g (x - x0) +
            supportFunctionApproximationOmegaStarUpperTerm
              hatP Q F β hx_argmax hhatP_int g hg := by
  classical
  constructor
  · -- The public derivative statement reuses the determinant-free fixed-argmax bridge.
    exact
      smoothSupportFunctionApproximation_hasFDerivAt_of_fixedArgmax
        hatP Q F x0 β hx_argmax hx_unique hhatP_int hcv hlc
  · intro g hg
    let hx_det : (hessian F x).det ≠ 0 := Classical.choose hg
    let hg_det :
        supportFunctionApproximationDualLocalNormAt
            hatP Q F β hx_argmax hhatP_int hx_det g <
          (β : ℝ) := Classical.choose_spec hg
    have hbase :=
      smoothSupportFunctionApproximation_hasFDerivAt_and_omegaStar_upper_bound_of_detNeZero
        hatP Q F x0 β hx_argmax hx_unique hhatP_int hcv hlc hx_det
    have hineq := hbase.2 g hg_det
    -- Rewrite only the hidden Chapter 5 remainder witness back to the public owner.
    simpa [supportFunctionApproximationOmegaStarUpperTerm_eq_of_detNeZero
      hatP Q F β hx_argmax hhatP_int g hx_det hg_det,
      hx_det, hg_det] using hineq

/-- Formula (7.3.4) under the active-domain assumptions of Lemma 7.10. -/
theorem smoothSupportFunctionApproximation_hasFDerivAt
    {s : StrongDual ℝ E} {x : E}
    [IsStandardSelfConcordantOn (interior Q) F]
    (hx_argmax : x ∈ Argmaxβ hatP F β s)
    (hx_unique : ∀ u : E, u ∈ Argmaxβ hatP F β s → u = x)
    (hhatP_int : hatP ⊆ interior Q) (hcv : Convex ℝ hatP) (hlc : IsLocallyClosed hatP) :
    HasFDerivAt (Uβ hatP F x0 β)
      (ContinuousLinearMap.apply ℝ ℝ (x - x0)) s := by
  -- The derivative statement is exactly the determinant-free fixed-argmax bridge.
  exact
    smoothSupportFunctionApproximation_hasFDerivAt_of_fixedArgmax
      hatP Q F x0 β hx_argmax hx_unique hhatP_int hcv hlc

end
