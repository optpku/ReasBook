/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib

/-! Stability of strict inner and outer inclusions in the Hausdorff metric. -/
namespace FlatnessBits.BodyInterior
open Metric Topology Filter

/-- A ball around a point in K protects the point against perturbing K.
If the point were separated from L, maximize the separating functional
over the displacement ball and approximate the translated maximizer in L. -/
theorem protected_point {n : ℕ} (K L : ConvexBody (Fin n → ℝ)) {x : Fin n → ℝ}
    {r : ℝ} (hr : 0 < r) (hx : closedBall x r ⊆ (K : Set (Fin n → ℝ)))
    (hd : dist K L < r) : x ∈ (L : Set (Fin n → ℝ)) := by
  by_contra h
  obtain ⟨f,c,hL,hc⟩ := geometric_hahn_banach_closed_point L.convex L.isClosed h
  obtain ⟨v,hv,hmax⟩ := (isCompact_closedBall (0 : Fin n → ℝ) r).exists_isMaxOn
    ⟨0,mem_closedBall_self hr.le⟩ f.continuous.continuousOn
  have hxv : x + v ∈ (K : Set (Fin n → ℝ)) := by
    apply hx
    simpa [mem_closedBall,dist_eq_norm] using hv
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hxv
    (show hausdorffDist (K : Set (Fin n → ℝ)) L < r from hd) ConvexBody.hausdorffEDist_ne_top
  have hdiff : x + v - y ∈ closedBall (0 : Fin n → ℝ) r := by
    simpa [mem_closedBall,dist_eq_norm] using hxy.le
  have hle : f (x + v - y) ≤ f v := hmax hdiff
  rw [map_sub,map_add] at hle
  linarith [hL y hy]

theorem stable {n : ℕ} {S T : Set (Fin n → ℝ)} (hS : IsCompact S) (hT : IsOpen T)
    (K : ConvexBody (Fin n → ℝ)) (h₁ : S ⊆ interior (K : Set (Fin n → ℝ)))
    (h₂ : (K : Set (Fin n → ℝ)) ⊆ T) :
    ∀ᶠ L : ConvexBody (Fin n → ℝ) in 𝓝 K,
      S ⊆ (L : Set (Fin n → ℝ)) ∧ (L : Set (Fin n → ℝ)) ⊆ T := by
  obtain ⟨r,hr,hinner⟩ := hS.exists_thickening_subset_open isOpen_interior h₁
  obtain ⟨d,hd,houter⟩ := K.isCompact.exists_thickening_subset_open hT h₂
  filter_upwards [ball_mem_nhds K (half_pos hr), ball_mem_nhds K hd] with L hL hL'
  constructor
  · intro x hx
    apply protected_point K L (half_pos hr) _ (by rwa [dist_comm])
    intro y hy
    exact interior_subset (hinner (mem_thickening_iff.mpr
      ⟨x,hx,(mem_closedBall.mp hy).trans_lt (half_lt_self hr)⟩))
  · intro y hy
    apply houter
    apply mem_thickening_iff.mpr
    exact exists_dist_lt_of_hausdorffDist_lt hy
      (show hausdorffDist (L : Set (Fin n → ℝ)) K < d from hL') ConvexBody.hausdorffEDist_ne_top

end FlatnessBits.BodyInterior
