/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

universe u

namespace Metric

variable {α : Type u} [PseudoMetricSpace α]

/-- The directed distance from `E` to `F`, interpreted as an attained max–min
when both sets are nonempty and compact. -/
noncomputable def excess (E F : Set α) : ℝ :=
  sSup ((fun x ↦ infDist x F) '' E)

/-- A directed-distance bound is a nearest-point bound on nonempty compact sets. -/
theorem excess_le_iff (E F : Set α) (hE : IsCompact E) (hneE : E.Nonempty)
    (hF : IsCompact F) (hneF : F.Nonempty) (r : ℝ) :
    excess E F ≤ r ↔ ∀ x ∈ E, ∃ y ∈ F, dist x y ≤ r := by
  -- Compactness bounds the image of the continuous distance function.
  have hbounded := hE.bddAbove_image (continuous_infDist_pt F).continuousOn
  constructor
  · intro h x hx
    -- A nearest point realizes the infimum, which lies below the supremum.
    obtain ⟨y, hy, hdist⟩ := hF.exists_infDist_eq_dist hneF x
    refine ⟨y, hy, ?_⟩
    rw [← hdist]
    exact (le_csSup hbounded (Set.mem_image_of_mem _ hx)).trans h
  · intro h
    -- Each witness bounds the infimum, hence also their supremum.
    refine csSup_le (hneE.image (fun x ↦ infDist x F)) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact (infDist_le_dist_of_mem hy).trans hxy

/-- The supremum defining directed distance is attained on a nonempty compact source. -/
theorem excess_exists_max (E F : Set α) (hE : IsCompact E) (hneE : E.Nonempty) :
    ∃ x ∈ E, excess E F = infDist x F := by
  -- The continuous distance function attains its supremum on the compact source.
  exact hE.exists_sSup_image_eq hneE (continuous_infDist_pt F).continuousOn

/-- Directed distance from a pair to a singleton is the larger of the two distances. -/
theorem excess_pair_singleton (a b c : α) :
    excess {a, b} {c} = max (dist a c) (dist b c) := by
  -- The image consists of the two singleton distances, whose supremum is their maximum.
  rw [excess, Set.image_pair, infDist_singleton, infDist_singleton, csSup_pair]

end Metric
