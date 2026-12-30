/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_1.ch8_sec8_1_theorem_8_2
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_8.ch3_sec3_8_theorem_3_24
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

-- Semantic theorem search via `lean_leansearch` was unavailable in this environment, so this file
-- uses mathlib's canonical `AffineMap` and `ConvexOn` APIs for the finite-affine-maximum model
-- behind Corollary 8.3.

-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section Corollary83

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type v}
variable {domain : Set E} {zLR : E → ℝ} {branches : Finset ι}
variable {affineBranch : ι → E →ᵃ[ℝ] ℝ}

private theorem affine_branch_convexOn
    (hdomain : Convex ℝ domain) (i : ι) :
    ConvexOn ℝ domain (affineBranch i) := by
  have hid : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x) := convexOn_id convex_univ
  simpa using (hid.comp_affineMap (affineBranch i)).subset (by simp) hdomain

private theorem convexOn_sup'_affine_branch
    (hdomain : Convex ℝ domain) (hbranches : branches.Nonempty) :
    ConvexOn ℝ domain (fun x ↦ branches.sup' hbranches (fun i ↦ affineBranch i x)) := by
  classical
  induction hbranches using Finset.Nonempty.cons_induction with
  | singleton i =>
      simpa using affine_branch_convexOn hdomain i
  | cons i s his hs ih =>
      have hsup :
          ConvexOn ℝ domain
            (fun x ↦ max (affineBranch i x) (s.sup' hs (fun j ↦ affineBranch j x))) := by
        simpa using (affine_branch_convexOn hdomain i).sup ih
      refine hsup.congr fun x hx ↦ ?_
      have hcons :
          (Finset.cons i s his).sup' (Finset.cons_nonempty his) (fun j ↦ affineBranch j x) =
            max (affineBranch i x) (s.sup' hs (fun j ↦ affineBranch j x)) := by
        simpa using
          (show
            (Finset.cons i s his).sup' (Finset.cons_nonempty his) (fun j ↦ affineBranch j x) =
              (fun j ↦ affineBranch j x) i ⊔ s.sup' hs (fun j ↦ affineBranch j x)
            from Finset.sup'_cons hs (fun j ↦ affineBranch j x))
      exact hcons.symm

section FiniteAffineMaximum

variable (hbranches : branches.Nonempty)
variable (hmax : ∀ x ∈ domain, zLR x = branches.sup' hbranches (fun i ↦ affineBranch i x))

include hbranches hmax

/-- Corollary 8.3 (1) in pointwise form: if `z_LR` is represented on `domain` as the maximum of
finitely many affine branches, then at each chosen `x ∈ domain` one branch is active and
dominates all the others there. -/
theorem z_lr_piecewise_linear_at
    {x : E} (hx : x ∈ domain) :
    ∃ i ∈ branches, zLR x = affineBranch i x ∧
      ∀ j ∈ branches, affineBranch j x ≤ affineBranch i x := by
  obtain ⟨i, hi, hsup⟩ := branches.exists_mem_eq_sup' hbranches (fun j ↦ affineBranch j x)
  refine ⟨i, hi, ?_, ?_⟩
  · calc
      zLR x = branches.sup' hbranches (fun j ↦ affineBranch j x) := hmax x hx
      _ = affineBranch i x := hsup
  · intro j hj
    rw [← hsup]
    exact Finset.le_sup' (fun k ↦ affineBranch k x) hj

/-- Corollary 8.3 (1). If `z_LR` is given on its domain by the maximum of finitely many affine
functions as in `(8.4)`, then on each point of the domain it agrees with an active affine branch;
this is the piecewise-linear part of the corollary. -/
theorem z_lr_piecewise_linear_on_domain
    : ∀ x ∈ domain, ∃ i ∈ branches, zLR x = affineBranch i x ∧
      ∀ j ∈ branches, affineBranch j x ≤ affineBranch i x := by
  intro x hx
  exact z_lr_piecewise_linear_at hbranches hmax hx

/-- Corollary 8.3 (2). Over its convex domain, the Lagrangian-relaxation value function `z_LR`
is convex in `λ` whenever it is represented there as the maximum of finitely many affine
functions. -/
theorem z_lr_convex_on_domain
    (hdomain : Convex ℝ domain) :
    ConvexOn ℝ domain zLR :=
  (convexOn_sup'_affine_branch hdomain hbranches).congr fun x hx ↦ (hmax x hx).symm

omit hbranches hmax

end FiniteAffineMaximum

end Corollary83

open scoped Matrix
noncomputable section
namespace Lagrangian83

variable {m n r : ℕ}

/-- One representative per nonempty active face suffices for *every* bounded
objective. A dual optimum identifies the face by its positive coordinates. -/
lemma finite_representatives (C : Matrix (Fin r) (Fin n) ℝ) (d : Fin r → ℝ)
    (hp : (polyhedron_le_set C d).Nonempty) :
    ∃ V : Finset (Fin n → ℝ), V.Nonempty ∧ (↑V : Set _) ⊆ polyhedron_le_set C d ∧
      ∀ w, BddAbove (primal_objective_values C d w) →
        ∃ v ∈ V, ∀ x ∈ polyhedron_le_set C d, w ⬝ᵥ x ≤ w ⬝ᵥ v := by
  classical
  let F := {I : Set (Fin r) // (active_constraint_face C d I).Nonempty}
  let rep : F → Fin n → ℝ := fun I => I.property.some
  let V := (Finset.univ : Finset F).image rep
  have he : (active_constraint_face C d ∅).Nonempty :=
    ⟨hp.some, fun i hi => (Set.notMem_empty i hi).elim, fun i _ => hp.some_mem i⟩
  refine ⟨V, ⟨rep ⟨∅, he⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨I,_,rfl⟩ := Finset.mem_image.mp hx
    exact mem_polyhedron_of_mem_active_constraint_face I.property.some_mem
  intro w hb
  have hd : (dual_feasible_region C w).Nonempty := by
    by_contra hn
    exact ((primal_objective_unbounded_iff_dual_feasible_region_empty C d w hp).mpr
      (Set.not_nonempty_iff_eq_empty.mp hn)) hb
  obtain ⟨x,hx,u,hu,hval,hmax,_⟩ := exists_optimal_primal_dual_pair C d w hp hd
  have hface (y : Fin n → ℝ) :=
    mem_face_set_iff_mem_active_constraint_face_of_support
      (x := y) (A := C) (b := d) (c := w) (δ := w ⬝ᵥ x) (u := u) hu.2 hu.1 hval.symm
  let I : F := ⟨{i | 0 < u i}, x, (hface x).mp (mem_face_set_iff.mpr ⟨hx,rfl⟩)⟩
  refine ⟨rep I, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  intro y hy
  rw [(mem_face_set_iff.mp ((hface (rep I)).mpr I.property.some_mem)).2]
  exact hmax.2 ⟨y,hy,rfl⟩

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
  (Q : Set (Fin n → ℝ))

def branch (x : Fin n → ℝ) : (Fin m → ℝ) →ᵃ[ℝ] ℝ where
  toFun l := c ⬝ᵥ x + l ⬝ᵥ (b - A *ᵥ x)
  linear := {
    toFun := fun l => l ⬝ᵥ (b - A *ᵥ x)
    map_add' := by intros; rw [add_dotProduct]
    map_smul' := by intros; rw [smul_dotProduct]; rfl }
  map_vadd' := by intros; simp [add_dotProduct, add_left_comm]; ring

def domain : Set (Fin m → ℝ) :=
  {l | 0 ≤ l ∧ lagrangian_relaxation_value A b c Q l ≠ ⊤}

lemma branch_le
    {l} (hl : l ∈ domain A b c Q) {x} (hx : x ∈ convexHull ℝ Q) :
    branch A b c x l ≤ (lagrangian_relaxation_value A b c Q l).toReal := by
  have h := lagrangian_objective_le_lagrangian_relaxation_value_of_mem_convex_hull A b c Q l hx
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal hl.2 (ne_of_gt ((EReal.bot_lt_coe _).trans_le h))]
  exact h

lemma convex_domain : Convex ℝ (domain A b c Q) := by
  intro l hl k hk a e ha he hae
  refine ⟨add_nonneg (smul_nonneg ha hl.1) (smul_nonneg he hk.1), ?_⟩
  let z := fun l => (lagrangian_relaxation_value A b c Q l).toReal
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top (a * z l + e * z k))
  rw [lagrangian_relaxation_value_eq_sSup]
  apply sSup_le
  rintro _ ⟨x,hx,rfl⟩
  have hx' := subset_convexHull ℝ Q hx
  apply EReal.coe_le_coe
  have h := (affine_branch_convexOn (affineBranch := branch A b c) convex_univ x).2
    (Set.mem_univ l) (Set.mem_univ k) ha he hae
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (branch_le A b c Q hl hx') ha)
    (mul_le_mul_of_nonneg_left (branch_le A b c Q hk hx') he))

/-- Equation (8.4), using face representatives in place of vertices. -/
theorem finite_maximum (hp : (convexHull ℝ Q).Nonempty)
    (C : Matrix (Fin r) (Fin n) ℝ) (d : Fin r → ℝ)
    (hQ : convexHull ℝ Q = polyhedron_le_set C d) :
    ∃ V : Finset (Fin n → ℝ), ∃ hv : V.Nonempty,
      ∀ l ∈ domain A b c Q, (lagrangian_relaxation_value A b c Q l).toReal =
        V.sup' hv (fun x => branch A b c x l) := by
  obtain ⟨V,hv,hsub,hrep⟩ := finite_representatives C d (hQ ▸ hp)
  refine ⟨V,hv,?_⟩
  intro l hl
  let w := c - l ᵥ* A
  have hb : BddAbove (primal_objective_values C d w) := by
    refine ⟨(lagrangian_relaxation_value A b c Q l).toReal - l ⬝ᵥ b, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [show w = c - l ᵥ* A from rfl, ← penalizedObjective_eq_dualizedObjective]
    exact branch_le A b c Q hl (hQ.symm ▸ (show x ∈ polyhedron_le_set C d from hx))
  obtain ⟨v,hvV,hvmax⟩ := hrep w hb
  refine le_antisymm (le_trans ?_ (Finset.le_sup' (fun x => branch A b c x l) hvV))
    (Finset.sup'_le _ _ fun x hx => branch_le A b c Q hl (hQ.symm ▸ hsub hx))
  have hbot := lagrangian_objective_le_lagrangian_relaxation_value_of_mem_convex_hull
    A b c Q l hp.some_mem
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal hl.2 (ne_of_gt ((EReal.bot_lt_coe _).trans_le hbot)),
    lagrangian_relaxation_value_eq_sSup]
  apply sSup_le
  rintro _ ⟨x,hx,rfl⟩
  apply EReal.coe_le_coe
  change c ⬝ᵥ x + l ⬝ᵥ (b - A *ᵥ x) ≤ c ⬝ᵥ v + l ⬝ᵥ (b - A *ᵥ v)
  rw [penalizedObjective_eq_dualizedObjective, penalizedObjective_eq_dualizedObjective]
  exact add_le_add (hvmax x (hQ ▸ subset_convexHull ℝ Q hx)) le_rfl

/-- Corollary 8.3 from (8.2) for a rational mixed-integer easy block. -/
theorem piecewise_linear_convex {m₂ p : ℕ} (hp : p ≤ n)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ) (b₂ : Fin m₂ → ℝ)
    (hq : HasSection81RationalPresentation A₂ b₂)
    (hf : (mixed_integer_equality_lagrangian_base_set hp A₂ b₂).Nonempty) :
    let S := mixed_integer_equality_lagrangian_base_set hp A₂ b₂
    let D := domain A b c S
    let z := fun l => (lagrangian_relaxation_value A b c S l).toReal
    ConvexOn ℝ D z ∧ ∃ V : Finset (Fin n → ℝ), V.Nonempty ∧
      ∀ l ∈ D, ∃ x ∈ V, z l = branch A b c x l ∧
        ∀ y ∈ V, branch A b c y l ≤ branch A b c x l := by
  intro S D z
  obtain ⟨_,C,d,h⟩ := SplitMixedInteger.convexHull_mixedIntegerEqualityBase_eq_polyhedron
    hp A₂ b₂ hq
  have H : (convexHull ℝ S).Nonempty := hf.mono (subset_convexHull ℝ S)
  obtain ⟨V,hv,hm⟩ := finite_maximum A b c S H C d h
  exact ⟨z_lr_convex_on_domain hv hm (convex_domain A b c S), V,hv,
    z_lr_piecewise_linear_on_domain hv hm⟩

end Lagrangian83
end
