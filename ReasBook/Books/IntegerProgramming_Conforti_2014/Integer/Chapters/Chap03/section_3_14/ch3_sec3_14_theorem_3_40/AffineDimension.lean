/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_14.ch3_sec3_14_theorem_3_40
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_8.ch3_sec3_8_proposition_3_25

/-!
Theorem 3.40 with the signed affine dimension of §3.4.2. The parent
module proves the linear-span bound. Here the two dimensions are compared
before passing to the number of generators of a particular vector.
-/

namespace Theorem340

variable {n : ℕ} {X : Set (Fin n → ℝ)} {v : Fin n → ℝ}

/-- The original finite-family conclusion, comparing the cardinal in ℤ
so that a bound of -1 is not silently truncated to zero. -/
def HasBound (X : Set (Fin n → ℝ)) (v : Fin n → ℝ) (d : ℤ) : Prop :=
  ∃ q : ℕ, ∃ r : Fin q → (Fin n → ℝ), (∀ j, r j ∈ X) ∧ LinearIndependent ℝ r ∧
    (q : ℤ) ≤ d ∧ ∃ coeff : Fin q → ℝ, (∀ j, 0 ≤ coeff j) ∧ v = ∑ j, coeff j • r j

theorem span_eq (X : Set (Fin n → ℝ)) :
    Submodule.span ℝ X = vectorSpan ℝ (insert 0 X) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert 0 X)]
  simp [vsub_eq_sub]

theorem dimension_of_origin (h : (0 : Fin n → ℝ) ∈ affineSpan ℝ X) :
    (Module.finrank ℝ (Submodule.span ℝ X) : ℤ) = faceDimension325 X := by
  have hn : X.Nonempty := (affineSpan_nonempty ℝ).mp ⟨0,h⟩
  rw [faceDimension325, if_pos hn, direction_affineSpan, span_eq,
    vectorSpan_insert_eq_vectorSpan h]

/-- This is exact even when X is empty. -/
theorem dimension_off_origin (h : (0 : Fin n → ℝ) ∉ affineSpan ℝ X) :
    (Module.finrank ℝ (Submodule.span ℝ X) : ℤ) = faceDimension325 X + 1 := by
  rcases X.eq_empty_or_nonempty with rfl | hn
  · simp
  have hlt : affineSpan ℝ X < affineSpan ℝ (insert 0 X) := by
    refine lt_of_le_of_ne (affineSpan_mono ℝ (Set.subset_insert _ _)) fun he => h ?_
    rw [he]
    exact subset_affineSpan ℝ _ (Set.mem_insert _ _)
  obtain ⟨x,hx⟩ := hn
  have hlow := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hlt ⟨x,subset_affineSpan ℝ _ hx⟩)
  rw [direction_affineSpan,direction_affineSpan] at hlow
  have hupp := finrank_vectorSpan_insert_le_set ℝ X 0
  rw [span_eq,faceDimension325,if_pos (show X.Nonempty from ⟨x,hx⟩),direction_affineSpan]
  omega

/-- Transport the parent theorem without changing its generators or coefficients. -/
theorem of_linear_bound (hv : v ∈ PointedCone.hull ℝ X) {d : ℤ}
    (hd : (Module.finrank ℝ (Submodule.span ℝ X) : ℤ) ≤ d) : HasBound X v d := by
  obtain ⟨q,r,hr,hi,hq,hc⟩ := exists_linearIndependent_conicCombination_of_mem_hull hv
  exact ⟨q,r,hr,hi,le_trans (by exact_mod_cast hq) hd,hc⟩

/-- The printed bound holds when the affine span contains the origin. -/
theorem printed_of_origin (hv : v ∈ PointedCone.hull ℝ X)
    (h : (0 : Fin n → ℝ) ∈ affineSpan ℝ X) : HasBound X v (faceDimension325 X) :=
  of_linear_bound hv (dimension_of_origin h).le

/-- Unconditional affine form of the conic Carathéodory bound. -/
theorem affine_add_one (hv : v ∈ PointedCone.hull ℝ X) :
    HasBound X v (faceDimension325 X + 1) := by
  apply of_linear_bound hv
  by_cases h : (0 : Fin n → ℝ) ∈ affineSpan ℝ X
  · rw [dimension_of_origin h]
    omega
  · exact (dimension_off_origin h).le

theorem zero_budget : HasBound X v 0 ↔ v = 0 := by
  constructor
  · rintro ⟨q,r,_,_,hq,c,_,he⟩
    have : q = 0 := by omega
    subst q
    simpa using he
  · rintro rfl
    exact ⟨0,0,fun j => Fin.elim0 j,linearIndependent_empty_type,by simp,0,
      fun j => Fin.elim0 j,by simp⟩

theorem zero_target (X : Set (Fin n → ℝ)) (d : ℤ) :
    HasBound X 0 d ↔ 0 ≤ d := by
  constructor
  · rintro ⟨q,_,_,_,hq,_⟩
    omega
  · intro h
    obtain ⟨q,r,hr,hi,hq,hc⟩ := (zero_budget (X := X)).mpr rfl
    exact ⟨q,r,hr,hi,hq.trans h,hc⟩

theorem printed_zero_iff (X : Set (Fin n → ℝ)) :
    HasBound X 0 (faceDimension325 X) ↔ X.Nonempty := by
  rw [zero_target]
  rcases X.eq_empty_or_nonempty with rfl|hn
  · simp
  · rw [faceDimension325,if_pos hn]
    exact iff_of_true (by omega) hn

/-- Section 3.4.4 explicitly gives cone(∅) = {0}. -/
theorem empty_hull (v : Fin n → ℝ) :
    v ∈ PointedCone.hull ℝ (∅ : Set (Fin n → ℝ)) ↔ v = 0 := by
  constructor
  · intro hv
    apply (zero_budget (X := (∅ : Set (Fin n → ℝ)))).mp
    simpa using affine_add_one hv
  · rintro rfl
    exact zero_mem _

theorem empty_case (n : ℕ) :
    let X : Set (Fin n → ℝ) := ∅
    faceDimension325 X = -1 ∧ (0 : Fin n → ℝ) ∈ PointedCone.hull ℝ X ∧
    ¬ HasBound X 0 (faceDimension325 X) ∧ HasBound X 0 (faceDimension325 X + 1) := by
  dsimp
  simp [zero_target]

theorem singleton_dimension (x : Fin n → ℝ) : faceDimension325 {x} = 0 := by
  simp [faceDimension325,direction_affineSpan]

/-- If the only available vector is zero (including the zero-dimensional
ambient space), only the empty family is needed. -/
theorem zero_singleton (v : Fin n → ℝ) :
    v ∈ PointedCone.hull ℝ ({0} : Set (Fin n → ℝ)) ↔
      HasBound {0} v (faceDimension325 ({0} : Set (Fin n → ℝ))) := by
  constructor
  · exact fun hv => printed_of_origin hv (subset_affineSpan ℝ _ rfl)
  · rw [singleton_dimension,zero_budget]
    rintro rfl
    exact zero_mem _

/-- A nonempty counterexample with a nonzero target. The extra term in
the corrected bound is attained, even with only one generator available. -/
theorem singleton_counterexample :
    let X : Set (Fin 1 → ℝ) := {1}
    (1 : Fin 1 → ℝ) ∈ PointedCone.hull ℝ X ∧ faceDimension325 X = 0 ∧
    ¬ HasBound X 1 (faceDimension325 X) ∧ HasBound X 1 (faceDimension325 X + 1) ∧
    Module.finrank ℝ (Submodule.span ℝ X) = 1 ∧
    HasBound X 1 (Module.finrank ℝ (Submodule.span ℝ X)) := by
  intro X
  have hv : (1 : Fin 1 → ℝ) ∈ PointedCone.hull ℝ X := by
    apply mem_hull_iff.mpr
    exact ⟨1,fun _ => 1,fun _ => rfl,fun _ => 1,fun _ => zero_le_one,by simp⟩
  have hd : faceDimension325 X = 0 := singleton_dimension _
  have hfail : ¬ HasBound X 1 (faceDimension325 X) := by
    rw [hd,zero_budget]
    exact one_ne_zero
  have hout : (0 : Fin 1 → ℝ) ∉ affineSpan ℝ X :=
    fun h => hfail (printed_of_origin hv h)
  have hr := dimension_off_origin hout
  exact ⟨hv,hd,hfail,affine_add_one hv,by omega,of_linear_bound hv le_rfl⟩

/-- The entire line x₀ = 1 misses zero. Nevertheless every vector in its
cone satisfies the printed one-term bound, not just the zero target. -/
theorem origin_not_necessary :
    let X := {x : Fin 2 → ℝ | x 0 = 1}
    (0 : Fin 2 → ℝ) ∉ affineSpan ℝ X ∧ faceDimension325 X = 1 ∧
      ∀ v ∈ PointedCone.hull ℝ X, HasBound X v (faceDimension325 X) := by
  intro X
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have ha : affineSpan ℝ X = AffineSubspace.mk' (1 : Fin 2 → ℝ) f.ker := by
    have hs : X = (AffineSubspace.mk' (1 : Fin 2 → ℝ) f.ker : Set (Fin 2 → ℝ)) := by
      ext x
      change x 0 = 1 ↔ x ∈ AffineSubspace.mk' (1 : Fin 2 → ℝ) f.ker
      rw [AffineSubspace.mem_mk',LinearMap.mem_ker,vsub_eq_sub]
      exact sub_eq_zero.symm
    rw [hs,AffineSubspace.affineSpan_coe]
  have hd : faceDimension325 X = 1 := by
    rw [faceDimension325,if_pos (show X.Nonempty from ⟨1,rfl⟩),ha,AffineSubspace.direction_mk']
    have hf : LinearMap.range f = ⊤ :=
      LinearMap.range_eq_top.mpr (fun y => ⟨fun _ => y,rfl⟩)
    have hr := f.finrank_range_add_finrank_ker
    rw [hf,finrank_top] at hr
    simp at hr
    omega
  refine ⟨?_,hd,?_⟩
  · rw [ha,AffineSubspace.mem_mk',LinearMap.mem_ker,vsub_eq_sub]
    change (0 : ℝ) - 1 ≠ 0
    norm_num
  intro v hv
  by_cases hz : v = 0
  · subst v
    exact (printed_zero_iff X).mpr ⟨1,rfl⟩
  obtain ⟨q,r,hr,c,hc,he⟩ := mem_hull_iff.mp hv
  have hs : v 0 = ∑ j, c j := by
    rw [he,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply,smul_eq_mul,show r j 0 = 1 from hr j,mul_one]
  have hp : 0 < v 0 := by
    rw [hs]
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => hc j)) fun h => hz ?_
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp h.symm
    rw [he]
    exact Finset.sum_eq_zero fun j hj => by rw [hall j hj,zero_smul]
  let x := (v 0)⁻¹ • v
  have hx : x 0 = 1 := inv_mul_cancel₀ hp.ne'
  have hne : x ≠ 0 := fun heq => one_ne_zero (hx.symm.trans (congrFun heq 0))
  refine ⟨1,fun _ => x,fun _ => hx,linearIndependent_unique_iff.mpr hne,
    by rw [hd]; simp,fun _ => v 0,fun _ => hp.le,?_⟩
  simp [x,smul_smul,hp.ne']

end Theorem340
