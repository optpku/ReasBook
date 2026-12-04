/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace Metric

/-- The minimum enclosing radius, interpreted on nonempty finite subsets of `ℂ` as
the infimum over centers of the largest distance to a point of the set. -/
noncomputable def enclosingRadius (Z : Set ℂ) : ℝ :=
  sInf (Set.range (fun c : ℂ ↦ sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z)))

/-- The supremum of distances from a center to a nonempty finite set is nonnegative. -/
private lemma supDistanceNonneg (Z : Set ℂ) (hfinite : Z.Finite)
    (hne : Z.Nonempty) (c : ℂ) :
    0 ≤ sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z) := by
  -- Any point of the set supplies a nonnegative lower bound for the supremum.
  obtain ⟨z, hz⟩ := hne
  exact (norm_nonneg (z - c)).trans
    (le_csSup (hfinite.image _).bddAbove (Set.mem_image_of_mem _ hz))

/-- The enclosing radius of a nonempty finite set is nonnegative. -/
theorem enclosingRadius_nonneg (Z : Set ℂ) (hfinite : Z.Finite) (hne : Z.Nonempty) :
    0 ≤ enclosingRadius Z := by
  -- Every center has a nonnegative objective, so its infimum is nonnegative.
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨c, rfl⟩
  exact supDistanceNonneg Z hfinite hne c

/-- The supremum of distances to a nonempty finite set tends to infinity as the
center leaves compact sets. -/
private lemma tendstoSupDistanceCocompact (Z : Set ℂ) (hfinite : Z.Finite)
    (hne : Z.Nonempty) :
    Filter.Tendsto (fun c : ℂ ↦ sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z))
      (Filter.cocompact ℂ) Filter.atTop := by
  -- A fixed point controls the objective from below by the reverse triangle inequality.
  obtain ⟨z, hz⟩ := hne
  refine Filter.tendsto_atTop.2 ?_
  intro B
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (B + ‖z‖)] with c hc
  have hdist : ‖z - c‖ ≤ sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z) :=
    le_csSup (hfinite.image _).bddAbove (Set.mem_image_of_mem _ hz)
  have htriangle := norm_sub_norm_le c z
  rw [norm_sub_rev c z] at htriangle
  linarith

/-- A nonempty finite set has a center attaining its enclosing radius. -/
theorem enclosingRadius_exists_center (Z : Set ℂ) (hfinite : Z.Finite)
    (hne : Z.Nonempty) :
    ∃ c : ℂ, sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z) = enclosingRadius Z := by
  -- The continuous objective is coercive, hence has a global minimum.
  have hcontinuous : Continuous (fun c : ℂ ↦ sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z)) :=
    hfinite.isCompact.continuous_sSup (continuous_snd.sub continuous_fst).norm
  obtain ⟨c, hc⟩ := hcontinuous.exists_forall_le (tendstoSupDistanceCocompact Z hfinite hne)
  refine ⟨c, le_antisymm ?_ ?_⟩
  · -- A global minimum is a lower bound for all values in the defining range.
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨d, rfl⟩
    exact hc d
  · -- Conversely, the infimum is bounded by the value at this center.
    refine csInf_le ?_ (Set.mem_range_self c)
    refine ⟨0, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact supDistanceNonneg Z hfinite hne d

section

-- Local instance justification (instance diamond): retain the metric instance path
-- from `Complex.Norm` in `closedBall`, despite the additional `Complex.Basic` import.
attribute [local instance 2000] SeminormedAddCommGroup.toPseudoMetricSpace
-- Local instance justification (instance diamond): retain the original additive-group
-- path into that metric rather than the definitionally equal normed-field path.
attribute [local instance 2000] NormedAddCommGroup.toSeminormedAddCommGroup

/-- A nonempty finite set has enclosing radius at most `r` exactly when some
closed ball of radius `r` contains it. -/
theorem enclosingRadius_le_iff (Z : Set ℂ) (hfinite : Z.Finite) (hne : Z.Nonempty)
    (r : ℝ) : enclosingRadius Z ≤ r ↔ ∃ c : ℂ, Z ⊆ closedBall c r := by
  constructor
  · -- At an attaining center every distance is bounded by the radius.
    intro hr
    obtain ⟨c, hc⟩ := enclosingRadius_exists_center Z hfinite hne
    refine ⟨c, ?_⟩
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have hdist := le_csSup (hfinite.image (fun z : ℂ ↦ ‖z - c‖)).bddAbove
      (Set.mem_image_of_mem (fun z : ℂ ↦ ‖z - c‖) hz)
    exact hdist.trans (hc.trans_le hr)
  · -- A containing ball bounds one objective value, and hence the infimum.
    rintro ⟨c, hc⟩
    have hbound : BddBelow (Set.range (fun d : ℂ ↦ sSup ((fun z : ℂ ↦ ‖z - d‖) '' Z))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨d, rfl⟩
      exact supDistanceNonneg Z hfinite hne d
    refine (csInf_le hbound (Set.mem_range_self c)).trans ?_
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa only [dist_eq_norm] using (mem_closedBall.mp (hc hz))

end

/-- The enclosing radius of four points, allowing repetitions, is the infimum
of their four distances maximized at each center. -/
theorem enclosingRadius_fourPoints (w2 w3 w4 : ℂ) :
    enclosingRadius {0, w2, w3, w4} =
      sInf (Set.range (fun c : ℂ ↦
        max ‖c‖ (max ‖w2 - c‖ (max ‖w3 - c‖ ‖w4 - c‖)))) := by
  -- Expand the finite supremum at each center; insertion also allows repeated points.
  have hmax (c : ℂ) : sSup ((fun z : ℂ ↦ ‖z - c‖) '' {0, w2, w3, w4}) =
      max ‖c‖ (max ‖w2 - c‖ (max ‖w3 - c‖ ‖w4 - c‖)) := by
    simp only [Set.image_insert_eq, Set.image_singleton, zero_sub, norm_neg]
    rw [csSup_insert (((Set.finite_singleton _).insert _).insert _).bddAbove
        (Set.insert_nonempty _ _),
      csSup_insert ((Set.finite_singleton _).insert _).bddAbove
        (Set.insert_nonempty _ _), csSup_pair]
  -- Pointwise equality identifies the ranges and their infima.
  unfold enclosingRadius
  simp only [hmax]

end Metric
