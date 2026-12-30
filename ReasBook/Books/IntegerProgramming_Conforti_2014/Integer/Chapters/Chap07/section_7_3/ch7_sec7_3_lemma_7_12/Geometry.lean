/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_3.ch7_sec7_3_example_7_10

namespace Lift712
noncomputable section
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def slice (S : Set E) (L : E →ₗ[ℝ] ℝ) (d : ℝ) := {x ∈ S | L x = d}

omit [FiniteDimensional ℝ E] in
theorem level {S : Set E} {L : E →ₗ[ℝ] ℝ} {d : ℝ} (h : ∀ x ∈ S, L x = d)
    {x : E} (hx : x ∈ affineSpan ℝ S) : L x = d := by
  refine affineSpan_induction (p := fun y => L y = d) hx h ?_
  intro c u v w hu hv hw
  simp [vsub_eq_sub,vadd_eq_add,hu,hv,hw]

theorem grow {S T : Set E} (hn : S.Nonempty) (hs : S ⊆ T)
    {L : E →ₗ[ℝ] ℝ} {d : ℝ} (he : ∀ x ∈ S, L x = d)
    {x : E} (hx : x ∈ T) (hne : L x ≠ d) : polyhedronDim S < polyhedronDim T := by
  have hl : affineSpan ℝ S < affineSpan ℝ T := SetLike.lt_iff_le_and_exists.mpr
    ⟨affineSpan_mono ℝ hs,x,subset_affineSpan ℝ _ hx,fun h => hne (level he h)⟩
  obtain ⟨u,hu⟩ := hn
  exact Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hl
    ⟨u,subset_affineSpan ℝ S hu⟩)

abbrev Pair := ℝ × ℝ
def base (S : Set E) := (LinearMap.inl ℝ E Pair) '' S
def coord : (E × Pair) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ E Pair)
def line (r : ℝ) : (E × Pair) →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ E Pair) - r • coord

theorem base_dim (S : Set E) : polyhedronDim (base S) = polyhedronDim S := by
  let f := LinearMap.inl ℝ E Pair
  have he : base S = f.toAffineMap '' S := rfl
  unfold polyhedronDim
  rw [he,← AffineSubspace.map_span,AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective f LinearMap.inl_injective
    (affineSpan ℝ S).direction).finrank_eq.symm

theorem add_two {S : Set E} {T : Set (E × Pair)} (hn : S.Nonempty) (hs : base S ⊆ T)
    {u v : E} {y z : ℝ} (hu : (u,1,y) ∈ T) (hv : (v,1,z) ∈ T) (hne : y ≠ z) :
    polyhedronDim S + 2 ≤ polyhedronDim T := by
  have nb : (base S).Nonempty := hn.image _
  let U := insert (u,1,y) (base S)
  have h1 : polyhedronDim (base S) < polyhedronDim U :=
    grow nb (subset_insert _ _) (L := coord) (d := 0) (by rintro _ ⟨x,_,rfl⟩; rfl)
      (mem_insert _ _) one_ne_zero
  have h2 : polyhedronDim U < polyhedronDim T := by
    refine grow (Set.insert_nonempty _ _) (insert_subset hu hs) (L := line y) (d := 0) ?_ hv ?_
    · rintro _ (rfl|⟨x,_,rfl⟩) <;> simp [line,coord]
    · change z - y * 1 ≠ 0
      rw [mul_one]
      exact sub_ne_zero.mpr hne.symm
  rw [base_dim] at h1
  omega

theorem upper {S : Set E} {T : Set (E × Pair)} (hs : ∀ x ∈ T, x.1 ∈ S) :
    polyhedronDim T ≤ polyhedronDim S + 2 := by
  let D := (affineSpan ℝ S).direction
  let f : (D × Pair) →ₗ[ℝ] (E × Pair) := D.subtype.prodMap LinearMap.id
  have h : (affineSpan ℝ T).direction ≤ LinearMap.range f := by
    rw [direction_affineSpan, vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨(⟨x.1 - y.1,AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S (hs x hx))
      (subset_affineSpan ℝ S (hs y hy))⟩,x.2 - y.2),rfl⟩
  have hu := (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le f)
  simpa [polyhedronDim,D,Pair,Module.finrank_prod] using hu

theorem slack {S : Set E} {L : E →ₗ[ℝ] ℝ} {d : ℝ}
    (hf : IsFacetOf S (slice S L d)) : ∃ x ∈ S, L x ≠ d := by
  by_contra! h
  have he : slice S L d = S := Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx,h x hx⟩)
  have hd := hf.2.2
  rw [he] at hd
  omega

/-- A valid lifted inequality is a facet iff two tight generators on x=1
have different y. No full-dimensionality or nondegeneracy assumption is needed. -/
theorem geometry {S : Set E} {T : Set (E × Pair)}
    {L : E →ₗ[ℝ] ℝ} {H : (E × Pair) →ₗ[ℝ] ℝ} {d : ℝ}
    (hf : IsFacetOf S (slice S L d)) (hb : base S ⊆ convexHull ℝ T)
    (hp : ∀ x ∈ convexHull ℝ T, x.1 ∈ S)
    (hxy : ∀ x ∈ T, x.2 = 0 ∨ x.2.1 = 1)
    {u v : E} {y z : ℝ} (hu : (u,1,y) ∈ T) (hv : (v,1,z) ∈ T) (hne : y ≠ z)
    (he : ∀ x, H (x,0) = L x) (hvalid : ∀ p ∈ convexHull ℝ T, H p ≤ d) :
    IsFacetOf (convexHull ℝ T) (slice (convexHull ℝ T) H d) ↔
      ∃ i j : E, ∃ r s : ℝ, (i,1,r) ∈ slice T H d ∧ (j,1,s) ∈ slice T H d ∧ r ≠ s := by
  let P := convexHull ℝ T
  let F := slice P H d
  let G := slice S L d
  have hsub : base G ⊆ F := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hb ⟨x,hx.1,rfl⟩,(he x).trans hx.2⟩
  have hnp : F.Nonempty := (hf.1.image _).mono hsub
  have hft : F ⊆ P := fun _ h => h.1
  obtain ⟨w,hw,hw'⟩ := slack hf
  have hwp : (w,(0 : Pair)) ∈ P := hb ⟨w,hw,rfl⟩
  have nhw : H (w,0) ≠ d := by rw [he]; exact hw'
  constructor
  · intro hfacet
    by_contra hnot
    have hl : ∃ r, ∀ x ∈ slice T H d, line r x = 0 := by
      by_cases ha : ∃ i : E, ∃ r : ℝ, (i,1,r) ∈ slice T H d
      · obtain ⟨i,r,hi⟩ := ha
        refine ⟨r,?_⟩
        rintro ⟨j,t,s⟩ hj
        rcases hxy _ hj.1 with ht|ht
        · change (t,s) = (0,0) at ht
          simp only [Prod.mk.injEq] at ht
          simp [line,coord,ht.1,ht.2]
        · change t = 1 at ht
          subst t
          have hr : r = s := by_contra fun h => hnot ⟨i,j,r,s,hi,hj,h⟩
          simp [line,coord,hr]
      · refine ⟨0,?_⟩
        rintro ⟨i,t,s⟩ hi
        rcases hxy _ hi.1 with ht|ht
        · change (t,s) = (0,0) at ht
          simp only [Prod.mk.injEq] at ht
          simp [line,coord,ht.2]
        · change t = 1 at ht
          subst t
          exact (ha ⟨i,s,hi⟩).elim
    obtain ⟨r,hr⟩ := hl
    have hline : ∀ x ∈ F, line r x = 0 := by
      intro x hx
      exact level hr (convexHull_subset_affineSpan _ ((SaturatedFlow.hull_tight T H d
        (fun p ht => hvalid p (subset_convexHull ℝ T ht)) x hx.1).2 hx.2))
    let U := insert (w,(0 : Pair)) F
    have h1 : polyhedronDim F < polyhedronDim U :=
      grow hnp (subset_insert _ _) (L := H) (d := d) (fun _ hx => hx.2) (mem_insert _ _) nhw
    have h2 : polyhedronDim U < polyhedronDim P := by
      have hh : ∀ x ∈ U, line r x = 0 := by
        rintro _ (rfl|h)
        · simp [line,coord]
        exact hline _ h
      by_cases hy : y = r
      · exact grow (Set.insert_nonempty _ _) (insert_subset hwp hft) hh
          (subset_convexHull ℝ T hv) (by simp [line,coord,← hy,sub_ne_zero.mpr hne.symm])
      · exact grow (Set.insert_nonempty _ _) (insert_subset hwp hft) hh
          (subset_convexHull ℝ T hu) (by simp [line,coord,sub_ne_zero.mpr hy])
    have hd : polyhedronDim F + 1 = polyhedronDim P := hfacet.2.2
    omega
  · rintro ⟨i,j,r,s,hi,hj,hrs⟩
    have hd := add_two hf.1 hsub
      (u := i) (v := j) (y := r) (z := s)
      ⟨subset_convexHull ℝ T hi.1,hi.2⟩ ⟨subset_convexHull ℝ T hj.1,hj.2⟩ hrs
    have hbnd := upper hp
    have hg : polyhedronDim G + 1 = polyhedronDim S := hf.2.2
    have hu' : polyhedronDim F < polyhedronDim P :=
      grow hnp hft (L := H) (d := d) (fun _ h => h.2) hwp nhw
    refine ⟨hnp,?_,?_⟩
    · rintro ⟨x,hx,ht⟩
      exact ⟨_,FlowCover79.separatorEqualitySet_eq_toExposed_of_mem hvalid hx ht⟩
    · change polyhedronDim F + 1 = polyhedronDim P
      change polyhedronDim G + 2 ≤ polyhedronDim F at hd
      change polyhedronDim P ≤ polyhedronDim S + 2 at hbnd
      omega

end
end Lift712
