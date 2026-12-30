/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib

/-! Compact families of convex bodies in the Hausdorff metric.
Convexity is closed because every fixed two-point interpolation has
continuous image on the hyperspace of nonempty compact sets. -/

namespace FlatnessBits.BodyFamily
open TopologicalSpace

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem closed_inclusion (f : NonemptyCompacts V → NonemptyCompacts V)
    (hf : Continuous f) : IsClosed {K | f K ≤ K} := by
  simp_rw [← sup_eq_right]
  exact isClosed_eq (hf.sup continuous_id) continuous_id

private theorem closed_interpolation (a b : ℝ) :
    IsClosed {K : NonemptyCompacts V | ∀ x ∈ (K : Set V), ∀ y ∈ (K : Set V),
      a • x + b • y ∈ (K : Set V)} := by
  let g : V × V → V := fun p ↦ a • p.1 + b • p.2
  have hg : Continuous g := by unfold g; fun_prop
  let f : NonemptyCompacts V → NonemptyCompacts V :=
    fun K ↦ NonemptyCompacts.map g hg (K ×ˢ K)
  have hf : Continuous f :=
    hg.nonemptyCompacts_map.comp
      (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have he (K : NonemptyCompacts V) :
      (∀ x ∈ (K : Set V), ∀ y ∈ (K : Set V), a • x + b • y ∈ (K : Set V)) ↔ f K ≤ K := by
    change _ ↔ g '' ((K : Set V) ×ˢ (K : Set V)) ⊆ (K : Set V)
    constructor
    · rintro h _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact h x hx y hy
    · intro h x hx y hy
      exact h ⟨(x,y),⟨hx,hy⟩,rfl⟩
  simp_rw [he]
  exact closed_inclusion f hf

theorem closed_convex : IsClosed {K : NonemptyCompacts V | Convex ℝ (K : Set V)} := by
  have he (K : NonemptyCompacts V) :
      Convex ℝ (K : Set V) ↔ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
        ∀ x ∈ (K : Set V), ∀ y ∈ (K : Set V), a • x + b • y ∈ (K : Set V) :=
    ⟨fun h a b ha hb hab _ hx _ hy ↦ h hx hy ha hb hab,
      fun h _ hx _ hy a b ha hb hab ↦ h a b ha hb hab _ hx _ hy⟩
  simp_rw [he, Set.setOf_forall]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      by simpa only [Set.setOf_forall] using (closed_interpolation (V := V) a b)

omit [NormedSpace ℝ V] in
theorem closed_contains (s : Set V) : IsClosed {K : NonemptyCompacts V | s ⊆ (K : Set V)} := by
  have he (K : NonemptyCompacts V) :
      s ⊆ (K : Set V) ↔ ∀ x : s, ({x.1} : NonemptyCompacts V) ≤ K := by
    change _ ↔ ∀ x : s, ({x.1} : Set V) ⊆ (K : Set V)
    simp [Set.subset_def]
  simp_rw [he, Set.setOf_forall]
  exact isClosed_iInter fun x ↦ closed_inclusion _ continuous_const

private def embed (K : ConvexBody V) : NonemptyCompacts V :=
  ⟨⟨K,K.isCompact⟩, K.nonempty⟩

theorem compact {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    IsCompact {K : ConvexBody (Fin n → ℝ) |
      Metric.closedBall a r ⊆ (K : Set (Fin n → ℝ)) ∧
      (K : Set (Fin n → ℝ)) ⊆ Metric.closedBall 0 1} := by
  have he : Isometry (embed (V := Fin n → ℝ)) := Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [he.isEmbedding.isCompact_iff]
  let S := {K : NonemptyCompacts (Fin n → ℝ) | (K : Set (Fin n → ℝ)) ⊆ Metric.closedBall 0 1}
  have hs : IsCompact S := NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)
  have h := (hs.inter_right (closed_contains (Metric.closedBall a r))).inter_right closed_convex
  convert h using 1
  ext K
  constructor
  · rintro ⟨L,⟨hin,hout⟩,rfl⟩
    exact ⟨⟨hout,hin⟩,L.convex⟩
  · rintro ⟨⟨hout,hin⟩,hcv⟩
    exact ⟨⟨K,hcv,K.isCompact,K.nonempty⟩,⟨hin,hout⟩,rfl⟩

end FlatnessBits.BodyFamily
