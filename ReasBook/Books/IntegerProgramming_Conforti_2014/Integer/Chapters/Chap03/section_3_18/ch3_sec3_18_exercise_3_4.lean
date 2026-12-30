/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_5_2.ch3_sec3_5_2_definition_3_5_2_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_18
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_definition_1_12
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_11.ch3_sec3_11_definition_3_11_extra_2
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_25

-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

-- Semantic search tool `lean_leansearch` was unavailable in this environment; this file reuses
-- mathlib's `dotProduct` notation `⬝ᵥ` together with the chapter-local `polytope_skeleton` owner
-- for vertex adjacency.

/-- Starting from the negative-cost coordinates, toggle `j` exactly when needed to obtain even
parity. -/
noncomputable def exercise_3_4_even_parity_indices {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Finset (Fin n) :=
  let I := Finset.univ.filter fun i ↦ c i < 0
  if Even I.card then I else if j ∈ I then I.erase j else insert j I

/-- The explicit `0,1` vector obtained from the even-parity index set. -/
noncomputable def exercise_3_4_even_parity_optimizer {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Fin n → ℝ :=
  fun i ↦ if i ∈ exercise_3_4_even_parity_indices c j then 1 else 0

/-- If a global minimizing vertex of `P` already lies in `S`, then it is optimal for the objective
restricted to `S`. -/
theorem global_vertex_optimal_on_vertex_subset
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {S : Set (P.extremePoints ℝ)}
    (c : Fin n → ℝ)
    {v : P.extremePoints ℝ}
    (hvmin : ∀ x : P.extremePoints ℝ, c ⬝ᵥ v ≤ c ⬝ᵥ x)
    (hvS : v ∈ S) :
    v ∈ S ∧ ∀ x ∈ S, c ⬝ᵥ v ≤ c ⬝ᵥ x := by
  refine ⟨hvS, ?_⟩
  intro x hxS
  exact hvmin x

namespace Vertex34

variable {n : ℕ} {P : Set (Fin n → ℝ)}

lemma finite (hp : Set.IsPolytope ℝ P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨s,hs,rfl⟩ := hp
  exact hs.subset extremePoints_convexHull_subset

lemma generated (hp : Set.IsPolytope ℝ P) : convexHull ℝ (P.extremePoints ℝ) = P := by
  have hc := ((finite hp).isCompact_convexHull ℝ).isClosed
  obtain ⟨s,hs,rfl⟩ := hp
  exact hc.closure_eq.symm.trans
    (closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ..))

/-- Separate a vertex from the convex hull of all the other vertices. -/
lemma expose (hp : Set.IsPolytope ℝ P) {v} (hv : v ∈ P.extremePoints ℝ) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ P.extremePoints ℝ, x ≠ v → f v < f x := by
  let T := P.extremePoints ℝ \ {v}
  have hf : T.Finite := (finite hp).diff
  have hsub : convexHull ℝ T ⊆ P :=
    (convexHull_mono (𝕜 := ℝ) (show T ⊆ P.extremePoints ℝ from Set.diff_subset)).trans
      (generated hp).subset
  have hn : v ∉ convexHull ℝ T := by
    intro h
    have he := inter_extremePoints_subset_extremePoints_of_subset hsub ⟨h,hv⟩
    exact (extremePoints_convexHull_subset he).2 rfl
  obtain ⟨f,u,hv',hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ..)
    (hf.isCompact_convexHull ℝ).isClosed hn
  exact ⟨f.toLinearMap,fun x hx h => hv'.trans (hu x (subset_convexHull ℝ T ⟨hx,h⟩))⟩

/-- A minimizing face is a polytope with precisely the minimizing vertices. -/
lemma face (hp : Set.IsPolytope ℝ P) (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (d : ℝ)
    (h : ∀ x ∈ P.extremePoints ℝ, d ≤ f x) :
    let F := P ∩ {x | f x = d}
    IsExtreme ℝ P F ∧ Set.IsPolytope ℝ F ∧
      F.extremePoints ℝ = P.extremePoints ℝ ∩ {x | f x = d} := by
  let F := P ∩ {x | f x = d}
  have hle : P ⊆ {x | d ≤ f x} :=
    (generated hp).symm.subset.trans (convexHull_min (fun x hx => h x hx)
      (convex_halfSpace_ge f.isLinear d))
  have he : IsExtreme ℝ P F := by
    refine ⟨Set.inter_subset_left,?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx,?_⟩
    have hx' : d ≤ f x := hle hx
    have hy' : d ≤ f y := hle hy
    have hh : f (a • x + b • y) = d := hz.2
    simp only [map_add,map_smul,smul_eq_mul] at hh
    change f x = d
    by_contra hne
    nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx' (Ne.symm hne)) ha,
      mul_le_mul_of_nonneg_left hy' hb.le,congrArg (fun t => t*d) hab]
  have hfin := (finite hp).subset he.extremePoints_subset_extremePoints
  have hgen : convexHull ℝ (F.extremePoints ℝ) = F := by
    obtain ⟨s,hs,hP⟩ := hp
    have hc : IsCompact P := hP ▸ hs.isCompact_convexHull ℝ
    have hv : Convex ℝ P := by rw [hP]; exact convex_convexHull ..
    exact (hfin.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans
      (closure_convexHull_extremePoints (hc.inter_right
        (isClosed_eq f.continuous_of_finiteDimensional continuous_const))
        (hv.inter (convex_hyperplane f.isLinear d)))
  refine ⟨he,⟨_,hfin,hgen.symm⟩,Set.Subset.antisymm ?_ ?_⟩
  · exact fun _ hx => ⟨he.extremePoints_subset_extremePoints hx,hx.1.2⟩
  · exact fun _ hx => inter_extremePoints_subset_extremePoints_of_subset he.subset
      ⟨⟨hx.1.1,hx.2⟩,hx.1⟩

/-- If v uniquely minimizes f, each second-best vertex w is adjacent to v.
Tilt f towards a functional exposing w until their values agree. -/
lemma second (hp : Set.IsPolytope ℝ P) (f : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    {v w} (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ)
    (hlt : f v < f w)
    (h : ∀ x ∈ P.extremePoints ℝ, x ≠ v → f w ≤ f x) :
    IsExtreme ℝ P (segment ℝ v w) := by
  obtain ⟨g,hg⟩ := expose hp hw
  have hvw : v ≠ w := fun he => hlt.ne (congrArg f he)
  let a := g v - g w
  let b := f w - f v
  let l := a • f + b • g
  have ha : 0 < a := sub_pos.mpr (hg v hv hvw)
  have hb : 0 < b := sub_pos.mpr hlt
  have eq : l v = l w := by simp [l,a,b]; ring
  have hgt (x) (hx : x ∈ P.extremePoints ℝ) (hxv : x ≠ v) (hxw : x ≠ w) : l w < l x :=
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h x hx hxv) ha.le)
      (mul_lt_mul_of_pos_left (hg x hx hxw) hb)
  obtain ⟨he,hp',hF⟩ := face hp l (l w) (by
    intro x hx
    by_cases hv' : x = v
    · rw [hv',eq]
    by_cases hw' : x = w
    · rw [hw']
    exact (hgt x hx hv' hw').le)
  have hs : P.extremePoints ℝ ∩ {x | l x = l w} = {v,w} := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      by_contra hn
      exact (hgt x hx (fun h => hn (.inl h)) (fun h => hn (.inr h))).ne' hx'
    · rintro (rfl|rfl)
      · exact ⟨hv,eq⟩
      · exact ⟨hw,rfl⟩
  have hseg := generated hp'
  rw [hF,hs,convexHull_pair] at hseg
  rwa [hseg]

/-- Resolve ties within the optimal face. No nondegeneracy or ordering of
the objective values is required. -/
lemma neighbor (hp : Set.IsPolytope ℝ P) (f : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (v x : P.extremePoints ℝ) (hx : x ≠ v)
    (hmin : ∀ y ∈ P.extremePoints ℝ, f v ≤ f y) :
    ∃ w : P.extremePoints ℝ, (polytope_skeleton P).Adj v w ∧ f w ≤ f x := by
  obtain ⟨w,⟨hw,hne⟩,hle⟩ := Set.exists_min_image (P.extremePoints ℝ \ {v.val}) f
    (finite hp).diff ⟨x.val,x.property,fun he => hx (Subtype.ext he)⟩
  rcases (hmin w hw).eq_or_lt with he|hlt
  · let F := P ∩ {z | f z = f v}
    obtain ⟨hext,hpoly,heq⟩ := face hp f (f v) hmin
    have hvF : v.val ∈ F.extremePoints ℝ := heq.symm ▸ (show v.val ∈ P.extremePoints ℝ ∩
      {z | f z = f v} from ⟨v.property,rfl⟩)
    have hwF : w ∈ F.extremePoints ℝ := by rw [show F.extremePoints ℝ = _ from heq]; exact ⟨hw,he.symm⟩
    obtain ⟨g,hg⟩ := expose hpoly hvF
    obtain ⟨u,⟨hu,huv⟩,hgu⟩ := Set.exists_min_image (F.extremePoints ℝ \ {v.val}) g
      (finite hpoly).diff ⟨w,hwF,hne⟩
    have he' := hext.trans (second hpoly g hvF hu (hg u hu huv) (fun z hz h => hgu z ⟨hz,h⟩))
    refine ⟨⟨u,hext.extremePoints_subset_extremePoints hu⟩,polytope_skeleton_adj_iff.mpr
      ⟨fun h => huv (congrArg Subtype.val h.symm),(isEdgeOf_segment_iff (Ne.symm huv)).mpr he'⟩,?_⟩
    exact (show f u = f v from hu.1.2).le.trans (hmin x x.property)
  · refine ⟨⟨w,hw⟩,polytope_skeleton_adj_iff.mpr ⟨fun h => hne (congrArg Subtype.val h.symm),
      (isEdgeOf_segment_iff (Ne.symm hne)).mpr ?_⟩,hle x ⟨x.property,fun he => hx (Subtype.ext he)⟩⟩
    exact second hp f v.property hw hlt (fun z hz h => hle z ⟨hz,h⟩)

def cost (c : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := c ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

end Vertex34

/-- Exercise 3.4(i). Outside the selected set the cheapest neighbor is optimal. -/
theorem optimize_over_vertex_subset_by_global_then_adjacent
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (S : Set (P.extremePoints ℝ))
    (c : Fin n → ℝ)
    {v v' : P.extremePoints ℝ}
    (hcover : ∀ ⦃y : P.extremePoints ℝ⦄, (polytope_skeleton P).Adj v y → y ∈ S)
    (hv'adj : (polytope_skeleton P).Adj v v')
    (hv'min : ∀ y : P.extremePoints ℝ, (polytope_skeleton P).Adj v y → c ⬝ᵥ v' ≤ c ⬝ᵥ y)
    (hp : Set.IsPolytope ℝ P) (hv : v ∉ S)
    (hmin : ∀ x ∈ P, c ⬝ᵥ v.val ≤ c ⬝ᵥ x) :
    v' ∈ S ∧ ∀ x ∈ S, c ⬝ᵥ v' ≤ c ⬝ᵥ x := by
  refine ⟨hcover hv'adj, ?_⟩
  intro x hxS
  rcases Vertex34.neighbor hp (Vertex34.cost c) v x (fun he => hv (he ▸ hxS))
    (fun y hy => hmin y hy.1) with ⟨y, hyadj, hyx⟩
  exact (hv'min y hyadj).trans hyx

/-- Helper for Exercise 3.4: on a `0,1` vector, the dot product is the sum over the coordinates
equal to `1`. -/
lemma dotProduct_eq_sum_one_coordinates_of_mem_zero_one_cube
    {n : ℕ} (c : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ zero_one_cube n) :
    c ⬝ᵥ x = Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
  classical
  -- Replace each coordinate contribution by `c i` or `0` according to whether `x i = 1`.
  calc
    c ⬝ᵥ x = ∑ i, if x i = 1 then c i else 0 := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (mem_zero_one_cube_iff.mp hx) i with hxi | hxi
      · simp [hxi]
      · simp [hxi]
    _ = Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
      rw [Finset.sum_filter]

/-- Helper for Exercise 3.4: the `1`-coordinates of the explicit optimizer are exactly its chosen
index set. -/
lemma exercise_3_4_even_parity_optimizer_one_coordinates
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Finset.univ.filter (fun i : Fin n ↦ exercise_3_4_even_parity_optimizer c j i = 1) =
      exercise_3_4_even_parity_indices c j := by
  classical
  -- The optimizer is the indicator function of the chosen index set.
  ext i
  by_cases hi : i ∈ exercise_3_4_even_parity_indices c j
  · simp [exercise_3_4_even_parity_optimizer, hi]
  · simp [exercise_3_4_even_parity_optimizer, hi]

/-- Helper for Exercise 3.4: the explicit optimizer is a `0,1` vector. -/
lemma exercise_3_4_even_parity_optimizer_mem_zero_one_cube
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    exercise_3_4_even_parity_optimizer c j ∈ zero_one_cube n := by
  classical
  rw [mem_zero_one_cube_iff]
  -- Each coordinate is defined by an indicator, so it is automatically `0` or `1`.
  intro i
  by_cases hi : i ∈ exercise_3_4_even_parity_indices c j
  · right
    simp [exercise_3_4_even_parity_optimizer, hi]
  · left
    simp [exercise_3_4_even_parity_optimizer, hi]

/-- Helper for Exercise 3.4: the chosen support has even cardinality. -/
lemma exercise_3_4_even_parity_indices_even_card
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Even (exercise_3_4_even_parity_indices c j).card := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  by_cases hEvenI : Even I.card
  · -- If the negative-cost support already has even size, nothing is toggled.
    simp [exercise_3_4_even_parity_indices, I, hEvenI]
  · have hOddI : Odd I.card := Nat.not_even_iff_odd.mp hEvenI
    by_cases hjI : j ∈ I
    · -- Removing one negative-cost coordinate flips odd cardinality to even.
      have hEraseEven : Even (I.erase j).card := by
        rw [Finset.card_erase_of_mem hjI]
        simpa using hOddI.tsub_odd odd_one
      simpa [exercise_3_4_even_parity_indices, I, hEvenI, hjI] using hEraseEven
    · -- Inserting one new coordinate also flips odd cardinality to even.
      have hInsertEven : Even (insert j I).card := by
        rw [Finset.card_insert_of_notMem hjI]
        simpa using hOddI.add_one
      simpa [exercise_3_4_even_parity_indices, I, hEvenI, hjI] using hInsertEven

/-- Helper for Exercise 3.4: the negative-cost support minimizes the objective among all supports
without the parity constraint. -/
lemma negative_cost_support_sum_le_sum
    {n : ℕ} (c : Fin n → ℝ) (T : Finset (Fin n)) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0;
    Finset.sum I c ≤ Finset.sum T c := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  have hIdecomp : Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := by
    -- Split the negative-cost support into the part kept by `T` and the part omitted by `T`.
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I T), Finset.sdiff_union_inter]
  have hTdecomp : Finset.sum T c = Finset.sum (T \ I) c + Finset.sum (T ∩ I) c := by
    -- Split `T` into the negative coordinates and the nonnegative coordinates it adds.
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T I), Finset.sdiff_union_inter]
  have hISdiffNonpos : Finset.sum (I \ T) c ≤ 0 := by
    -- Every coordinate removed from `I` still has negative cost.
    refine Finset.sum_nonpos fun i hi ↦ ?_
    exact le_of_lt ((Finset.mem_filter.mp (show i ∈ I from (Finset.mem_sdiff.mp hi).1)).2)
  have hTSdiffNonneg : 0 ≤ Finset.sum (T \ I) c := by
    -- Every coordinate added outside `I` has nonnegative cost.
    refine Finset.sum_nonneg fun i hi ↦ ?_
    exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hi).2 (by simp [I, hlt])
  calc
    Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := hIdecomp
    _ ≤ 0 + Finset.sum (I ∩ T) c := by gcongr
    _ = Finset.sum (I ∩ T) c := by ring
    _ = Finset.sum (T ∩ I) c := by rw [Finset.inter_comm]
    _ ≤ Finset.sum (T \ I) c + Finset.sum (T ∩ I) c := by linarith
    _ = Finset.sum T c := hTdecomp.symm

/-- Helper for Exercise 3.4: the chosen even-parity support has the same objective as the
negative-cost support in the even case, and incurs exactly one `|c j|` penalty in the odd case. -/
lemma exercise_3_4_even_parity_indices_sum
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0;
    Finset.sum (exercise_3_4_even_parity_indices c j) c =
      if Even I.card then Finset.sum I c else Finset.sum I c + |c j| := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  by_cases hEvenI : Even I.card
  · -- No toggle is needed when the negative-cost support already has even size.
    simp [exercise_3_4_even_parity_indices, I, hEvenI]
  · by_cases hjI : j ∈ I
    · -- Removing `j` deletes the negative term `c j`, so the objective increases by `|c j|`.
      have hjNeg : c j < 0 := (Finset.mem_filter.mp hjI).2
      have hErase :
          Finset.sum (I.erase j) c = Finset.sum I c + |c j| := by
        have hsum := Finset.sum_erase_add I c hjI
        have hAbs : |c j| = -c j := abs_of_neg hjNeg
        linarith
      simpa [exercise_3_4_even_parity_indices, I, hEvenI, hjI] using hErase
    · -- Inserting `j` adds the nonnegative term `c j`, which equals `|c j|`.
      have hjNonneg : 0 ≤ c j := not_lt.mp fun hjNeg ↦
        hjI (by simp [I, hjNeg])
      have hInsert :
          Finset.sum (insert j I) c = Finset.sum I c + |c j| := by
        rw [Finset.sum_insert hjI]
        have hAbs : |c j| = c j := abs_of_nonneg hjNonneg
        linarith
      simpa [exercise_3_4_even_parity_indices, I, hEvenI, hjI, add_comm] using hInsert

/-- Helper for Exercise 3.4: when the negative-cost support has odd size, any even-cardinality
support pays at least one minimum-absolute-cost toggle. -/
lemma odd_negative_cost_support_sum_add_min_abs_le_sum_of_even_card
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n)
    (hj : ∀ i, |c j| ≤ |c i|) (T : Finset (Fin n))
    (hIodd :
      ¬ Even ((Finset.univ.filter fun i : Fin n ↦ c i < 0).card))
    (hTeven : Even T.card) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0;
    Finset.sum I c + |c j| ≤ Finset.sum T c := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  have hTneI : T ≠ I := by
    -- Different parities force `T` to differ from the odd negative-cost support.
    intro hTI
    subst hTI
    exact hIodd hTeven
  have hIinter_le : Finset.sum I c ≤ Finset.sum (T ∩ I) c := by
    have hIdecomp : Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := by
      -- Split `I` into the coordinates kept by `T` and the negative ones omitted by `T`.
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I T), Finset.sdiff_union_inter]
    have hISdiffNonpos : Finset.sum (I \ T) c ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      exact le_of_lt ((Finset.mem_filter.mp (show i ∈ I from (Finset.mem_sdiff.mp hi).1)).2)
    calc
      Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := hIdecomp
      _ ≤ 0 + Finset.sum (I ∩ T) c := by gcongr
      _ = Finset.sum (I ∩ T) c := by ring
      _ = Finset.sum (T ∩ I) c := by rw [Finset.inter_comm]
  by_cases hTI : (T \ I).Nonempty
  · rcases hTI with ⟨k, hk⟩
    have hkNonneg : 0 ≤ c k := by
      exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hk).2 (by simp [I, hlt])
    have hTailNonneg : 0 ≤ Finset.sum ((T \ I).erase k) c := by
      -- All remaining terms in `T \ I` are still nonnegative.
      refine Finset.sum_nonneg fun i hi ↦ ?_
      exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp ((Finset.mem_erase.mp hi).2)).2
        (by simp [I, hlt])
    have hkLe : c k ≤ Finset.sum (T \ I) c := by
      have hsum := Finset.sum_erase_add (T \ I) c hk
      linarith
    have hMinLe : |c j| ≤ c k := by
      calc
        |c j| ≤ |c k| := hj k
        _ = c k := abs_of_nonneg hkNonneg
    have hTdecomp : Finset.sum T c = Finset.sum (T \ I) c + Finset.sum (T ∩ I) c := by
      -- Split `T` into the nonnegative extra coordinates and the negative coordinates.
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T I), Finset.sdiff_union_inter]
    calc
      Finset.sum I c + |c j| ≤ Finset.sum (T ∩ I) c + Finset.sum (T \ I) c := by
        linarith
      _ = Finset.sum T c := by
        rw [add_comm, hTdecomp]
  · have hTIEmpty : T \ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTI
    have hTsubI : T ⊆ I := by
      -- If `T \ I` is empty, every element of `T` already belongs to `I`.
      intro i hiT
      by_contra hiI
      have : i ∈ T \ I := by simp [hiT, hiI]
      rw [hTIEmpty] at this
      simp at this
    have hITNonempty : (I \ T).Nonempty := by
      by_contra hIT
      apply hTneI
      have hITEmpty : I \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIT
      ext i
      by_cases hiT : i ∈ T
      · have hiI : i ∈ I := hTsubI hiT
        simp [hiT, hiI]
      · have hiI : i ∉ I := by
          intro hiI
          have : i ∈ I \ T := by simp [hiI, hiT]
          rw [hITEmpty] at this
          simp at this
        simp [hiT, hiI]
    rcases hITNonempty with ⟨k, hk⟩
    have hkNeg : c k < 0 := (Finset.mem_filter.mp (show k ∈ I from (Finset.mem_sdiff.mp hk).1)).2
    have hTailNonpos : Finset.sum ((I \ T).erase k) c ≤ 0 := by
      -- All remaining omitted coordinates are still negative.
      refine Finset.sum_nonpos fun i hi ↦ ?_
      exact le_of_lt ((Finset.mem_filter.mp (show i ∈ I from (Finset.mem_sdiff.mp ((Finset.mem_erase.mp hi).2)).1)).2)
    have hSumLe : Finset.sum (I \ T) c ≤ c k := by
      have hsum := Finset.sum_erase_add (I \ T) c hk
      linarith
    have hMinLe : |c j| ≤ -c k := by
      calc
        |c j| ≤ |c k| := hj k
        _ = -c k := abs_of_neg hkNeg
    have hIdecomp : Finset.sum I c = Finset.sum (I \ T) c + Finset.sum T c := by
      -- Because `T ⊆ I`, the intersection term in the standard decomposition is exactly `T`.
      rw [← Finset.sum_union (Finset.sdiff_disjoint), Finset.sdiff_union_of_subset hTsubI]
    have hPenalty : Finset.sum (I \ T) c ≤ -|c j| := by
      linarith
    calc
      Finset.sum I c + |c j| = (Finset.sum (I \ T) c + Finset.sum T c) + |c j| := by
        rw [hIdecomp]
      _ ≤ Finset.sum T c := by
        linarith

/-- Exercise 3.4 (2). Choosing all negative-cost coordinates and, when their number is odd,
toggling a coordinate `j` of minimum absolute cost yields an optimal `0,1` vector with an even
number of `1`s. -/
theorem even_parity_zero_one_optimizer_spec
    {n : ℕ}
    (c : Fin n → ℝ)
    (j : Fin n)
    (hj : ∀ i, |c j| ≤ |c i|) :
    let S : Set (Fin n → ℝ) :=
      {x ∈ zero_one_cube n | Even ((Finset.univ.filter fun i : Fin n ↦ x i = 1).card)};
    exercise_3_4_even_parity_optimizer c j ∈ S ∧
      ∀ x ∈ S, c ⬝ᵥ exercise_3_4_even_parity_optimizer c j ≤ c ⬝ᵥ x := by
  classical
  let S : Set (Fin n → ℝ) :=
    {x ∈ zero_one_cube n | Even ((Finset.univ.filter fun i : Fin n ↦ x i = 1).card)}
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  have hOptCube : exercise_3_4_even_parity_optimizer c j ∈ zero_one_cube n :=
    exercise_3_4_even_parity_optimizer_mem_zero_one_cube c j
  have hOptSupport :
      Finset.univ.filter (fun i : Fin n ↦ exercise_3_4_even_parity_optimizer c j i = 1) =
        exercise_3_4_even_parity_indices c j :=
    exercise_3_4_even_parity_optimizer_one_coordinates c j
  have hOptEven :
      Even ((Finset.univ.filter fun i : Fin n ↦ exercise_3_4_even_parity_optimizer c j i = 1).card) := by
    -- The support description reduces parity to the chosen index set.
    rw [hOptSupport]
    exact exercise_3_4_even_parity_indices_even_card c j
  have hOptSum :
      c ⬝ᵥ exercise_3_4_even_parity_optimizer c j =
        Finset.sum (exercise_3_4_even_parity_indices c j) c := by
    -- Rewrite the optimizer objective as the sum over its chosen support.
    rw [dotProduct_eq_sum_one_coordinates_of_mem_zero_one_cube c hOptCube, hOptSupport]
  refine ⟨?_, ?_⟩
  · -- The optimizer is feasible: it is a `0,1` vector with even support size.
    exact ⟨hOptCube, hOptEven⟩
  · intro x hxS
    rcases hxS with ⟨hxCube, hxEven⟩
    have hxSum :
        c ⬝ᵥ x = Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c :=
      dotProduct_eq_sum_one_coordinates_of_mem_zero_one_cube c hxCube
    by_cases hEvenI : Even I.card
    · -- If the negative-cost support already has even size, it is feasible and optimal.
      have hChosen :
          Finset.sum (exercise_3_4_even_parity_indices c j) c = Finset.sum I c := by
        rw [exercise_3_4_even_parity_indices_sum (c := c) (j := j)]
        simp [I, hEvenI]
      have hMin :
          Finset.sum I c ≤ Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
        simpa [I] using
          negative_cost_support_sum_le_sum c
            (Finset.univ.filter fun i : Fin n ↦ x i = 1)
      rw [hOptSum, hChosen, hxSum]
      exact hMin
    · -- If the negative-cost support has odd size, every feasible support pays one minimum toggle.
      have hChosen :
          Finset.sum (exercise_3_4_even_parity_indices c j) c =
            Finset.sum I c + |c j| := by
        rw [exercise_3_4_even_parity_indices_sum (c := c) (j := j)]
        simp [I, hEvenI]
      have hMin :
          Finset.sum I c + |c j| ≤
            Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
        simpa [I] using
          odd_negative_cost_support_sum_add_min_abs_le_sum_of_even_card c j hj
            (Finset.univ.filter fun i : Fin n ↦ x i = 1) hEvenI hxEven
      rw [hOptSum, hChosen, hxSum]
      exact hMin

namespace Vertex34

variable {n : ℕ} {P : Set (Fin n → ℝ)}

/-- A global vertex attaining the minimum exists unless the polytope is empty. -/
theorem first_step (hp : Set.IsPolytope ℝ P) (c : Fin n → ℝ) :
    P = ∅ ∨ ∃ v : P.extremePoints ℝ, ∀ x ∈ P, c ⬝ᵥ v.val ≤ c ⬝ᵥ x := by
  rcases (P.extremePoints ℝ).eq_empty_or_nonempty with h|h
  · left
    simpa [h] using (generated hp).symm
  obtain ⟨v,hv,hm⟩ := Set.exists_min_image _ (cost c) (finite hp) h
  right
  refine ⟨⟨v,hv⟩,fun x hx => ?_⟩
  exact convexHull_min (fun y hy => hm y hy) (convex_halfSpace_ge (cost c).isLinear
    (cost c v)) ((generated hp).symm.subset hx)

/-- An execution returns the selected global vertex or any cheapest neighbor.
If no feasible vertex exists, the neighbor search is empty too. -/
theorem algorithm (hp : Set.IsPolytope ℝ P)
    (S : Set (P.extremePoints ℝ)) (c : Fin n → ℝ)
    (hs : ∀ v ∉ S, ∀ w, (polytope_skeleton P).Adj v w → w ∈ S)
    (v : P.extremePoints ℝ) (hv : ∀ x ∈ P, c ⬝ᵥ v.val ≤ c ⬝ᵥ x) :
    let N := {w | (polytope_skeleton P).Adj v w}
    let returns := fun w : P.extremePoints ℝ =>
      (v ∈ S ∧ w = v) ∨ (v ∉ S ∧ w ∈ N ∧ ∀ u ∈ N, c ⬝ᵥ w.val ≤ c ⬝ᵥ u.val)
    (S = ∅ ∧ N = ∅ ∧ ¬ ∃ w, returns w) ∨
    ((∃ w, returns w) ∧ ∀ w, returns w → w ∈ S ∧ ∀ x ∈ S, c ⬝ᵥ w.val ≤ c ⬝ᵥ x.val) := by
  intro N returns
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · have hn : N = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun w hw => (show w ∉ S by simp [h]) (hs v (by simp [h]) w hw))
    exact .inl ⟨h,hn,by simp [returns,h,hn]⟩
  right
  constructor
  · by_cases h : v ∈ S
    · exact ⟨v,.inl ⟨h,rfl⟩⟩
    obtain ⟨w,hw,_⟩ := neighbor hp (cost c) v x (fun he => h (he ▸ hx)) (fun y hy => hv y hy.1)
    have hf : N.Finite := Set.Finite.of_injOn (f := Subtype.val)
      (fun z _ => z.property) Subtype.val_injective.injOn (finite hp)
    obtain ⟨z,hz,hm⟩ := Set.exists_min_image N (fun u => c ⬝ᵥ u.val) hf ⟨w,hw⟩
    exact ⟨z,.inr ⟨h,hz,hm⟩⟩
  · rintro w (⟨h,rfl⟩|⟨h,hw,hm⟩)
    · exact global_vertex_optimal_on_vertex_subset c (fun y => hv y y.property.1) h
    · exact optimize_over_vertex_subset_by_global_then_adjacent P S c
        (fun {_} => hs v h _) hw hm hp h hv

end Vertex34

namespace Parity34

open EncodingSize

/-- Compare two unsigned binary words, consuming one low bit of each.
When the low bits are 1 and 0, comparison of the high parts must be strict,
so swap them and invert the Boolean result. Charges count bit cells in the
zero tests, low-bit tests, shifts, and return flag. -/
def leBits (x y : ℕ) : Bool × ℕ :=
  let cells := 4*(x.size+y.size+1)
  if x = 0 then (true,cells) else if y = 0 then (false,cells) else
    if x%2 ≤ y%2 then
      let p := leBits (x/2) (y/2)
      (p.1,p.2+cells)
    else
      let p := leBits (y/2) (x/2)
      (!p.1,p.2+cells)
termination_by x+y
decreasing_by all_goals omega

private lemma half (x : ℕ) (hx : x ≠ 0) : (x/2).size+1 ≤ x.size := by
  have h := Nat.lt_size_self x
  cases hs : x.size with
  | zero => rw [hs,pow_zero] at h; omega
  | succ k => rw [hs,pow_succ] at h; exact Nat.succ_le_succ (Nat.size_le.mpr (by omega))

theorem leBits_spec (x y : ℕ) : ((leBits x y).1 = true ↔ x ≤ y) ∧
    (leBits x y).2 ≤ (x.size+y.size+1)*(4*(x.size+y.size+1)) := by
  rw [leBits]
  dsimp only
  have h0 := Nat.le_mul_of_pos_left (4*(x.size+y.size+1)) (Nat.succ_pos (x.size+y.size))
  split
  · exact ⟨by simp_all,h0⟩
  next hx =>
    split
    · exact ⟨by simp; omega,h0⟩
    next hy =>
      have sx := half x hx
      have sy := half y hy
      split
      · obtain ⟨h,c⟩ := leBits_spec (x/2) (y/2)
        refine ⟨by simp only [h]; omega,?_⟩
        have hc := c.trans (Nat.mul_le_mul (show (x/2).size+(y/2).size+1 ≤ x.size+y.size by omega)
          (show 4*((x/2).size+(y/2).size+1) ≤ 4*(x.size+y.size+1) by omega))
        rw [Nat.succ_mul (x.size+y.size)]
        exact Nat.add_le_add_right hc _
      · obtain ⟨h,c⟩ := leBits_spec (y/2) (x/2)
        refine ⟨by simp only [Bool.not_eq_true',← Bool.not_eq_true,h]; omega,?_⟩
        have hc := c.trans (Nat.mul_le_mul (show (y/2).size+(x/2).size+1 ≤ x.size+y.size by omega)
          (show 4*((y/2).size+(x/2).size+1) ≤ 4*(x.size+y.size+1) by omega))
        rw [Nat.succ_mul (x.size+y.size)]
        exact Nat.add_le_add_right hc _
termination_by x+y
decreasing_by all_goals omega

/-- Two shift-and-add products, then a binary comparison. No rational division. -/
def absLE (a b : ℚ) : Bool × ℕ :=
  let l := BinaryEuclid.times a.num.natAbs b.den
  let r := BinaryEuclid.times b.num.natAbs a.den
  let p := leBits l.1.natAbs r.1.natAbs
  (p.1,l.2+r.2+p.2)

private lemma abs_cast (a : ℚ) : |(a : ℝ)| = (a.num.natAbs : ℝ) / a.den := by
  rw [Rat.cast_def,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ a.den from Nat.cast_nonneg _)]
  congr 1
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem absLE_spec (a b : ℚ) : (absLE a b).1 = true ↔ |(a : ℝ)| ≤ |(b : ℝ)| := by
  have h1 : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have h2 : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  rw [abs_cast,abs_cast,div_le_div_iff₀ h1 h2]
  simp only [absLE,(leBits_spec ..).1,(BinaryEuclid.times_spec ..).1,
    Int.natAbs_mul,Int.natAbs_natCast]
  exact_mod_cast Iff.rfl

private lemma product_size (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem absLE_cost {a b : ℚ} {L : ℕ} (ha : rational a ≤ L) (hb : rational b ≤ L) :
    (absLE a b).2 ≤ 100*(L+1)^2 := by
  rw [rational_eq] at ha hb
  obtain ⟨el,hl⟩ := BinaryEuclid.times_spec a.num.natAbs b.den
  obtain ⟨er,hr⟩ := BinaryEuclid.times_spec b.num.natAbs a.den
  simp only [Int.natAbs_natCast] at hl hr
  have cl := hl.trans (Nat.mul_le_mul (show a.num.natAbs.size+1 ≤ L+1 by omega)
    (show 5*(a.num.natAbs.size+b.den.size+2) ≤ 10*(L+1) by omega))
  have cr := hr.trans (Nat.mul_le_mul (show b.num.natAbs.size+1 ≤ L+1 by omega)
    (show 5*(b.num.natAbs.size+a.den.size+2) ≤ 10*(L+1) by omega))
  let x := a.num.natAbs*b.den
  let y := b.num.natAbs*a.den
  have sx : x.size ≤ a.num.natAbs.size+b.den.size := product_size ..
  have sy : y.size ≤ b.num.natAbs.size+a.den.size := product_size ..
  have cp := (leBits_spec x y).2.trans (Nat.mul_le_mul
    (show x.size+y.size+1 ≤ 2*(L+1) by omega) (show 4*(x.size+y.size+1) ≤ 8*(L+1) by omega))
  simp only [absLE,el,er,Int.natAbs_mul,Int.natAbs_natCast]
  unfold x y at cp
  nlinarith


variable {n : ℕ}

/-- Input records have a sign bit and two unsigned binary words. -/
def negative (q : ℚ) := decide (q.num < 0)

lemma negative_spec (q : ℚ) : negative q = true ↔ (q : ℝ) < 0 := by
  simp only [negative,decide_eq_true_eq,Rat.cast_lt_zero]
  rw [← not_le,Rat.num_nonneg,not_le]

structure State (n : ℕ) where
  best : Option (Fin n)
  odd : Bool
  work : ℕ
  deriving Repr

def pick (c : Fin n → ℚ) (i : Fin n) : Option (Fin n) → Fin n × ℕ
  | none => (i,0)
  | some j =>
    let p := absLE (c i) (c j)
    (if p.1 then i else j,p.2 + 2*rational (c j))

/-- First pass, from right to left. Keep a copy of the winning record and
its index and toggle the parity flag at each negative sign. The control
charge covers enumerating and copying a unary index (width n+1), scanning
and copying the next record and updating the two flags. A comparison also
reads the retained record and pays for both cross products. -/
def scan (c : Fin n → ℚ) : List (Fin n) → State n
  | [] => ⟨none,false,2⟩
  | i :: l =>
    let s := scan c l
    let p := pick c i s.best
    ⟨some p.1, if negative (c i) then !s.odd else s.odd,
      s.work+p.2+8*(n+rational (c i)+2)⟩

theorem scan_min (c : Fin n → ℚ) (l : List (Fin n)) :
    match (scan c l).best with
    | none => l = []
    | some j => j ∈ l ∧ ∀ i ∈ l, |(c j : ℝ)| ≤ |(c i : ℝ)| := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [scan]
    dsimp only
    cases he : (scan c l).best with
    | none =>
      rw [he] at ih
      change l = [] at ih
      simp [pick,ih]
    | some j =>
      rw [he] at ih
      change j ∈ l ∧ ∀ k ∈ l, |(c j : ℝ)| ≤ |(c k : ℝ)| at ih
      by_cases h : (absLE (c i) (c j)).1 = true
      · have hij := (absLE_spec ..).mp h
        simp only [pick,h,if_true]
        exact ⟨List.mem_cons_self,fun k hk => (List.mem_cons.mp hk).elim
          (fun he => he.symm ▸ le_rfl) (fun hk' => hij.trans (ih.2 _ hk'))⟩
      · have hji := le_of_not_ge (mt (absLE_spec ..).mpr h)
        simp only [pick,if_neg h]
        exact ⟨List.mem_cons_of_mem i ih.1,fun k hk => (List.mem_cons.mp hk).elim
          (fun he => he.symm ▸ hji) (fun hk' => ih.2 _ hk')⟩

theorem scan_even (c : Fin n → ℚ) (l : List (Fin n)) (hd : l.Nodup) :
    (scan c l).odd = false ↔
      Even (l.toFinset.filter (fun i => (c i : ℝ) < 0)).card := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    obtain ⟨hi,hd'⟩ := List.nodup_cons.mp hd
    specialize ih hd'
    have hi' : i ∉ l.toFinset.filter (fun i => (c i : ℝ) < 0) := by simp [hi]
    rw [scan,List.toFinset_cons,Finset.filter_insert]
    by_cases h : (c i : ℝ) < 0
    · simp only [negative_spec, h, if_true,Finset.card_insert_of_notMem hi',
        Nat.even_add_one,← ih]
      simp
    · simp only [negative_spec,h,if_false,ih]

/-- Second pass, writing one output bit per input record. -/
def bit (c : Fin n → ℚ) (s : State n) (i : Fin n) : Bool :=
  if s.odd && (s.best == some i) then !(negative (c i)) else negative (c i)

def emit (c : Fin n → ℚ) (s : State n) : List (Fin n) → List Bool × ℕ
  | [] => ([],1)
  | i :: l =>
    let p := emit c s l
    (bit c s i :: p.1,p.2+4*(n+rational (c i)+2))

def solve (c : Fin n → ℚ) : List Bool × ℕ :=
  let l := List.finRange n
  let s := scan c l
  let p := emit c s l
  (p.1,s.work+p.2)

theorem emit_bits (c : Fin n → ℚ) (s : State n) (l : List (Fin n)) :
    (emit c s l).1 = l.map (bit c s) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [emit,ih]

theorem solve_size (c : Fin n → ℚ) : (solve c).1.length = n := by simp [solve,emit_bits]

noncomputable def point (c : Fin n → ℚ) : Fin n → ℝ :=
  fun i => if (solve c).1[i.val]'(by rw [solve_size]; exact i.isLt) then 1 else 0

lemma point_apply (c : Fin n → ℚ) (i : Fin n) :
    point c i = if bit c (scan c (List.finRange n)) i then 1 else 0 := by
  unfold point
  simp [solve,emit_bits]

def feasible (n : ℕ) : Set (Fin n → ℝ) :=
  {x ∈ zero_one_cube n | Even (Finset.univ.filter (fun i => x i = 1)).card}

lemma empty_solution (c : Fin 0 → ℝ) (x : Fin 0 → ℝ) :
    x ∈ feasible 0 ∧ ∀ y ∈ feasible 0, c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  refine ⟨⟨mem_zero_one_cube_iff.mpr (fun i => Fin.elim0 i),by simp⟩,?_⟩
  intro y _
  simp [dotProduct]

/-- The mathematical statement for real costs needs no specified coordinate. -/
theorem real_optimum (c : Fin n → ℝ) :
    ∃ x ∈ feasible n, ∀ y ∈ feasible n, c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  cases n with
  | zero => exact ⟨0,empty_solution c 0⟩
  | succ k =>
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => |c i|)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k+1))).Nonempty)
    exact ⟨_,even_parity_zero_one_optimizer_spec c j (fun i => hj i (Finset.mem_univ i))⟩

/-- The selected coordinate is computed by the same pass as the parity bit. -/
theorem chosen (c : Fin (n+1) → ℚ) :
    ∃ j, (scan c (List.finRange (n+1))).best = some j ∧
      (∀ i, |(c j : ℝ)| ≤ |(c i : ℝ)|) ∧
      point c = exercise_3_4_even_parity_optimizer (fun i => (c i : ℝ)) j := by
  let l := List.finRange (n+1)
  have hm := scan_min c l
  cases he : (scan c l).best with
  | none =>
    rw [he] at hm
    change l = [] at hm
    have hh := congrArg List.length hm
    simp [l] at hh
  | some j =>
    rw [he] at hm
    change j ∈ l ∧ ∀ k ∈ l, |(c j : ℝ)| ≤ |(c k : ℝ)| at hm
    refine ⟨j,rfl,fun i => hm.2 i (by simp [l]),?_⟩
    have hp := scan_even c l (List.nodup_finRange _)
    rw [show l.toFinset = Finset.univ from List.toFinset_finRange _] at hp
    funext i
    rw [point_apply]
    unfold exercise_3_4_even_parity_optimizer exercise_3_4_even_parity_indices
    dsimp only
    change (if bit c (scan c l) i then (1 : ℝ) else 0) = _
    by_cases ho : (scan c l).odd = false
    · rw [if_pos (hp.mp ho)]
      simp [bit,ho,negative_spec]
    · have ho' : (scan c l).odd = true := by simpa using ho
      have hh := mt hp.mpr ho
      rw [if_neg hh]
      by_cases hij : i = j
      · subst i
        by_cases hn : (c j : ℝ) < 0
        · simp only [Finset.mem_filter,Finset.mem_univ,true_and,hn,if_true]
          simp [bit,ho',he,(negative_spec _).mpr hn]
        · have hn' : negative (c j) = false := by
            simpa using (show ¬ negative (c j) = true from mt (negative_spec _).mp hn)
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,hn,if_false]
          simp [bit,ho',he,hn']
      · by_cases hn : c j < 0 <;> simp [hn,bit,ho',he,hij,Ne.symm hij,negative_spec]

theorem optimal (c : Fin n → ℚ) :
    point c ∈ feasible n ∧
      ∀ y ∈ feasible n, (fun i => (c i : ℝ)) ⬝ᵥ point c ≤ (fun i => (c i : ℝ)) ⬝ᵥ y := by
  cases n with
  | zero => exact empty_solution _ _
  | succ k =>
    obtain ⟨j,_,hj,hx⟩ := chosen c
    rw [hx]
    exact even_parity_zero_one_optimizer_spec _ j hj

/-- A per-pass bound for every list of indices of the actual input. -/
theorem pass_cost (c : Fin n → ℚ) (l : List (Fin n)) :
    (scan c l).work + (emit c (scan c (List.finRange n)) l).2 ≤
      3 + l.length * (140*(rationalVector c+1)^2) := by
  let L := rationalVector c
  have bound (i) : rational (c i) ≤ L :=
    Finset.single_le_sum (f := fun i => rational (c i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hn : n ≤ L := by
    calc
      n = ∑ _ : Fin n, 1 := by simp
      _ ≤ L := Finset.sum_le_sum (fun i _ => show 1 ≤ rational (c i) by rw [rational_eq]; omega)
  have pickCost (i) (j : Option (Fin n)) : (pick c i j).2 ≤ 100*(L+1)^2 + 2*L := by
    cases j with
    | none => exact Nat.zero_le _
    | some j => exact Nat.add_le_add (absLE_cost (bound i) (bound j)) (Nat.mul_le_mul_left _ (bound j))
  induction l with
  | nil => simp [scan,emit]
  | cons i l ih =>
    have he : (pick c i (scan c l).best).2 + 12*(n+rational (c i)+2) ≤ 140*(L+1)^2 := by
      nlinarith [pickCost i (scan c l).best,bound i]
    unfold L at he
    rw [scan,emit,List.length_cons,add_mul,one_mul]
    dsimp only
    omega

/-- A fixed polynomial of the input bit length alone bounds the executed
bit scans. In particular, no output size or chosen coordinate is an input. -/
theorem polynomial (c : Fin n → ℚ) :
    (solve c).2 ≤ 3 + 140*(rationalVector c+1)^3 := by
  have h := pass_cost c (List.finRange n)
  rw [List.length_finRange] at h
  have hn : n ≤ rationalVector c := by
    calc
      n = ∑ _ : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => show 1 ≤ rational (c i) by rw [rational_eq]; omega)
  refine h.trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ (rationalVector c+1) * (140*(rationalVector c+1)^2) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Parity34

namespace Vertex34

/-- If the admissible set is empty, the textbook adjacency condition forces
the polytope to be empty or a singleton. Neither case admits an output. -/
theorem empty_cases {n : ℕ} {P : Set (Fin n → ℝ)}
    (hp : Set.IsPolytope ℝ P) (S : Set (P.extremePoints ℝ))
    (hs : ∀ v ∉ S, ∀ w, (polytope_skeleton P).Adj v w → w ∈ S) (hem : S = ∅) :
    P = ∅ ∨ ∃ v : P.extremePoints ℝ, P = {v.val} ∧
      ¬ ∃ w, (polytope_skeleton P).Adj v w := by
  subst S
  rcases first_step hp 0 with h|⟨v,hv⟩
  · exact .inl h
  have hn : ¬ ∃ w, (polytope_skeleton P).Adj v w := by
    rintro ⟨w,hw⟩
    exact hs v (by simp) w hw
  have he : P.extremePoints ℝ = {v.val} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr v.property)
    intro x hx
    by_contra hne
    obtain ⟨w,hw,_⟩ := neighbor hp (cost 0) v ⟨x,hx⟩
      (fun h => hne (congrArg Subtype.val h)) (fun y hy => hv y hy.1)
    exact hn ⟨w,hw⟩
  exact .inr ⟨v,by simpa [he] using (generated hp).symm,hn⟩

end Vertex34

namespace Parity34

/-- Complete executable specification. The mathematical point is decoded
from exactly the n output bits of solve. -/
theorem solve_spec {n : ℕ} (c : Fin n → ℚ) :
    (solve c).1.length = n ∧ point c ∈ feasible n ∧
    (∀ y ∈ feasible n, (fun i => (c i : ℝ)) ⬝ᵥ point c ≤ (fun i => (c i : ℝ)) ⬝ᵥ y) ∧
    (solve c).2 ≤ 3 + 140*(EncodingSize.rationalVector c+1)^3 :=
  ⟨solve_size c,(optimal c).1,(optimal c).2,polynomial c⟩

end Parity34
