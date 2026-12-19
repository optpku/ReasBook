/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_3_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_2_2.CoreTransport
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_2_2.PointwiseCore

-- Declarations for this item will be appended below by the statement pipeline.

open scoped Gradient
open MeasureTheory

noncomputable section

/-- Classical decidability for propositions, used to evaluate the interior-membership branch in
`universalBarrierAmbient`. -/
local instance {p : Prop} : Decidable p := Classical.propDecidable p

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance instMeasurableSpaceTheorem5422 : MeasurableSpace E := borel E
local instance instBorelSpaceTheorem5422 : BorelSpace E := ⟨rfl⟩

/- Theorem 5.4.2.2 lies in the chapter's universal-barrier / finite-dimensional convex-geometry
domain.

Sampled owner-style declarations:
* `universalBarrierVolume` from `Definition_5_4_2_2`, the source-facing owner of the volume term
  `V(x)`;
* `polarSetAt` and `mem_polarSetAt_iff` from `Definition_5_4_2_1`, the geometric owner behind
  that volume term;
* `IsSelfConcordantBarrierOnWith` from `Definition_5_3_2`, the chapter owner for self-concordant
  barriers on open convex domains;
* `polarSetAt_isCompact_convex` from `Theorem_5_4_2_1`, the preceding subsection's intrinsic
  finite-dimensional geometry theorem for the same based-polar construction.

Best owner abstraction:
* source-facing: the intrinsic universal barrier
  `universalBarrier c₁ Q : interior Q → ℝ`;
* core/canonical: `universalBarrierVolume Q x` together with
  `IsSelfConcordantBarrierOnWith (interior Q) ν F`;
* bridge/view: the ambient totalization
  `universalBarrierAmbient c₁ Q : E → ℝ`, used only to feed the Chapter 5 barrier owner.

Primitive data:
* a finite-dimensional real inner-product space `E`;
* a set `Q : Set E`;
* the proper-convex regime on `Q`: convexity together with the absence of affine lines;
* a scaling constant `c₁`.

Derived API:
* the positivity bridge `universalBarrierVolume_pos`;
* the intrinsic barrier owner
  `universalBarrier c₁ Q : interior Q → ℝ`;
* the source-facing identity `universalBarrier_eq_log_volume`;
* the ambient bridge `universalBarrierAmbient c₁ Q : E → ℝ`;
* the Chapter 5 barrier owner
  `IsSelfConcordantBarrierOnWith (interior Q) ν (universalBarrierAmbient c₁ Q)`;
* the intrinsic dimension factor `Module.finrank ℝ E`, which recovers the textbook dimension `n`
  on `EuclideanSpace ℝ (Fin n)`.

The previous version unnecessarily fixed the ambient space to `EuclideanSpace ℝ (Fin n)`. The
based-polar volume owner and the source formula `x ↦ c₁ log V(x)` are already intrinsic, so the
refined file keeps the same source mathematics while moving the public API to the canonical
finite-dimensional real inner-product owner level. The proper-convex/no-affine-line hypotheses are
kept only on the positivity bridge `universalBarrierVolume_pos` and on the final
self-concordance theorem, where they actually matter; the owner itself is just the source formula
`x ↦ c₁ log V(x)`. The ambient zero-extension is retained only as a thin bridge because
`IsSelfConcordantBarrierOnWith` is formulated for ambient maps `E → ℝ`. The theorem-level
positive constants are exposed on the canonical `NNRealˣ` surface rather than as ad hoc
positive-real subtypes. The final source-facing theorem keeps the textbook nonempty-interior
hypothesis while still expressing the ambient space intrinsically through `Module.finrank ℝ E`.
-/

-- Proof sketch: by Theorem 5.4.2.1 the based polar `polarSetAt Q x` is compact and has nonempty
-- interior under the proper-convex/no-affine-line hypotheses, so its finite-dimensional volume is
-- strictly positive.
/-- For a proper convex set `Q`, every interior based-polar body has strictly positive volume. This
positivity is the bridge that makes `log (universalBarrierVolume Q x)` the actual universal-barrier
formula rather than Lean's junk-value extension outside the proper-convex regime. -/
theorem universalBarrierVolume_pos
    (Q : Set E)
    (hQ_convex : Convex ℝ Q)
    (hQ_noAffineLine : ∀ ⦃x h : E⦄, h ≠ 0 → ¬ ∀ τ : ℝ, x + τ • h ∈ Q)
    (x : interior Q) :
    0 < universalBarrierVolume Q x := by
  -- The previous subsection gives nonempty interior for the based polar, hence positive volume.
  have hpolar_interior :
      (interior (polarSetAt Q (x : E))).Nonempty :=
    polarSetAt_interior_nonempty hQ_convex hQ_noAffineLine x.property
  have hpolar_pos : 0 < volume (polarSetAt Q (x : E)) :=
    Measure.measure_pos_of_nonempty_interior volume hpolar_interior
  -- Compactness of the based polar supplies the finiteness needed to pass to `toReal`.
  have hpolar_compact_convex : IsCompact (polarSetAt Q (x : E)) ∧ Convex ℝ (polarSetAt Q (x : E)) :=
    polarSetAt_isCompact_convex x.property
  have hpolar_compact : IsCompact (polarSetAt Q (x : E)) := hpolar_compact_convex.1
  have hpolar_lt_top : volume (polarSetAt Q (x : E)) < ⊤ :=
    hpolar_compact.measure_lt_top
  simpa [universalBarrierVolume] using ENNReal.toReal_pos hpolar_pos.ne' hpolar_lt_top.ne

/-- Helper for Theorem 5.4.2.2: on the empty domain, every barrier obligation is vacuous. -/
theorem empty_isSelfConcordantBarrierOnWith
    (ν : NNReal) (F : E → ℝ) :
    IsSelfConcordantBarrierOnWith (∅ : Set E) ν F := by
  -- The empty-domain branch is discharged directly because no pointwise obligation can fire.
  refine
    { toIsStandardSelfConcordantOn := ?_
      barrier_parameter_bound := ?_ }
  · refine
      { isOpen_domain := by simp
        contDiffOn := by simp
        convexOn := ?_
        third_deriv_bound := ?_ }
    · refine ⟨by simpa using (convex_empty : Convex ℝ (∅ : Set E)), ?_⟩
      intro x hx
      exact hx.elim
    · intro x hx u
      exact hx.elim
  · intro x hx u
    exact hx.elim

/-- Helper for Theorem 5.4.2.2: every constant function is a `0`-self-concordant barrier on the
whole space. -/
theorem constant_isSelfConcordantBarrierOnWith_univ
    (c : ℝ) :
    IsSelfConcordantBarrierOnWith (Set.univ : Set E) 0 (fun _ : E ↦ c) := by
  -- Reuse the quadratic-affine zero-self-concordance API specialized to a constant objective.
  have hself :
      IsSelfConcordantOnWith (Set.univ : Set E) 0 (fun _ : E ↦ c) := by
    simpa [quadraticAffineObjective] using
      (quadraticAffineObjective_isSelfConcordantOnWith_zero
        c (0 : E) (0 : E →L[ℝ] E) ContinuousLinearMap.isPositive_zero)
  refine
    { toIsStandardSelfConcordantOn := ?_
      barrier_parameter_bound := ?_ }
  · -- Increasing the self-concordance constant from `0` to `1` gives the standard owner.
    exact hself.of_le (by norm_num)
  · intro x hx u
    -- The constant objective has zero gradient and zero Hessian, so the barrier bound is exact.
    have hzero_selfAdjoint :
        IsSelfAdjoint (0 : E →L[ℝ] E) := by
      simpa using (IsSelfAdjoint.zero : IsSelfAdjoint (0 : E →L[ℝ] E))
    have hgrad :
        gradient (fun _ : E ↦ c) = fun _ : E ↦ (0 : E) := by
      simpa [quadraticAffineObjective] using
        quadraticAffineObjective_gradient_eq c (0 : E) (0 : E →L[ℝ] E) hzero_selfAdjoint
    have hhess :
        hessian (fun _ : E ↦ c) x = 0 := by
      simpa [quadraticAffineObjective] using
        quadraticAffineObjective_hessian_eq c (0 : E) (0 : E →L[ℝ] E) hzero_selfAdjoint x
    rw [hgrad, hhess]
    simp

/-- Helper for Theorem 5.4.2.2: when `E` has finrank `0`, the universal barrier ambient map is a
constant function on a subsingleton space, so the barrier parameter collapses to `0`. -/
theorem universalBarrierAmbient_isSelfConcordantBarrierOnWith_of_finrank_zero
    (c₁ : ℝ) {Q : Set E} (hfin : Module.finrank ℝ E = 0) :
    IsSelfConcordantBarrierOnWith (interior Q) 0 (universalBarrierAmbient c₁ Q) := by
  letI : Subsingleton E := Module.finrank_zero_iff.mp hfin
  by_cases hdom : (interior Q).Nonempty
  · -- Route correction: the zero-finrank branch avoids the missing analytic bridge by reducing
    -- the ambient universal barrier to a constant function on `Set.univ`.
    have hdom_univ : interior Q = (Set.univ : Set E) := by
      ext x
      constructor
      · intro hx
        simp
      · intro hx
        rcases hdom with ⟨y, hy⟩
        exact Subsingleton.elim y x ▸ hy
    have hfun :
        universalBarrierAmbient c₁ Q = fun _ : E ↦ universalBarrierAmbient c₁ Q 0 := by
      funext x
      exact congrArg (universalBarrierAmbient c₁ Q) (Subsingleton.elim x 0)
    simpa [hdom_univ, hfun] using
      constant_isSelfConcordantBarrierOnWith_univ (universalBarrierAmbient c₁ Q 0)
  · -- If the domain is empty, the barrier instance is completely vacuous.
    have hdom_empty : interior Q = (∅ : Set E) :=
      Set.not_nonempty_iff_eq_empty.mp hdom
    simpa [hdom_empty] using
      empty_isSelfConcordantBarrierOnWith (0 : NNReal) (universalBarrierAmbient c₁ Q)

/-- Helper for Theorem 5.4.2.2: isolate the genuinely positive-dimensional universal-barrier
bridge as the only remaining analytic frontier after splitting off the vacuous empty-domain case. -/
theorem exists_absolute_constants_universalBarrier_positiveFinrank :
    ∃ c₁ c₂ : NNRealˣ,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {Q : Set E},
        0 < Module.finrank ℝ E →
        Convex ℝ Q →
        (∀ ⦃x h : E⦄, h ≠ 0 → ¬ ∀ τ : ℝ, x + τ • h ∈ Q) →
        IsSelfConcordantBarrierOnWith (interior Q)
          ((c₂ : NNReal) * Module.finrank ℝ E)
          (universalBarrierAmbient (c₁ : ℝ) Q) := by
  rcases exists_absolute_constants_universalBarrierBarrierOnInterior with
    ⟨c₁, c₂, hpositive⟩
  refine ⟨c₁, c₂, ?_⟩
  intro E _ _ _ Q hfin hQ_convex hQ_noAffineLine
  by_cases hQint : (interior Q).Nonempty
  · -- The source regime is the nonempty-interior branch proved above.
    exact hpositive hfin hQint hQ_convex hQ_noAffineLine
  · -- Outside that regime, the barrier owner is vacuous on the empty domain.
    have hdom_empty : interior Q = (∅ : Set E) :=
      Set.not_nonempty_iff_eq_empty.mp hQint
    simpa [hdom_empty] using
      empty_isSelfConcordantBarrierOnWith
        (((c₂ : NNReal) * Module.finrank ℝ E : NNReal))
        (universalBarrierAmbient (c₁ : ℝ) Q)

-- Proof sketch: use the universal-barrier volume definition from Definition 5.4.2.2 and the
-- sharp one-dimensional marginal moment inequalities from the preceding subsection. These yield
-- standard self-concordance for `x ↦ c₁ log V(x)` on `interior Q` together with the barrier
-- gradient bound of order `n`, uniformly for absolute positive constants `c₁` and `c₂`. The
-- intrinsic formulation expresses this parameter as `c₂ * Module.finrank ℝ E`, which
-- specializes to the textbook `c₂ * n` on `EuclideanSpace ℝ (Fin n)`.
/-- Theorem 5.4.2.2, stated with the intrinsic owner and its ambient bridge: there exist absolute
positive constants `c₁` and `c₂` such that for every proper convex set `Q` in a finite-dimensional
real inner-product space `E`, the ambient bridge of the universal barrier
`x ↦ c₁ * log (V(x))` is a `((c₂ : NNReal) * Module.finrank ℝ E)`-self-concordant barrier on
`interior Q` under the source hypothesis that `interior Q` is nonempty. Specializing to
`E = EuclideanSpace ℝ (Fin n)` recovers the textbook `(c₂ * n)` parameter. -/
theorem exists_absolute_constants_universalBarrier_isSelfConcordantBarrierOnWith :
    ∃ c₁ c₂ : NNRealˣ,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {Q : Set E},
        (Convex ℝ Q) →
        (∀ ⦃x h : E⦄, h ≠ 0 → ¬ ∀ τ : ℝ, x + τ • h ∈ Q) →
        (interior Q).Nonempty →
        IsSelfConcordantBarrierOnWith (interior Q)
          ((c₂ : NNReal) * Module.finrank ℝ E)
          (universalBarrierAmbient (c₁ : ℝ) Q) :=
by
  rcases exists_absolute_constants_universalBarrier_positiveFinrank with ⟨c₁, c₂, hpositive⟩
  refine ⟨c₁, c₂, ?_⟩
  intro E _ _ _ Q hQ_convex hQ_noAffineLine hQ_interior
  by_cases hfin : Module.finrank ℝ E = 0
  · -- The degenerate branch is fully reduced to the constant-barrier helper proved above.
    simpa [hfin] using
      universalBarrierAmbient_isSelfConcordantBarrierOnWith_of_finrank_zero (c₁ : ℝ) hfin
  · -- Route correction: only the positive-dimensional bridge remains here.
    have hfin_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hfin
    exact hpositive hfin_pos hQ_convex hQ_noAffineLine

end
