/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_1.ch7_sec7_1_proposition_7_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_3.ch7_sec7_3_theorem_7_9

open scoped BigOperators

section Example710

variable {n : ℕ}

/-- The knapsack-cover excess `λ = ∑_{j ∈ C} a_j - b` from Example 7.10, viewed through the
single-node flow-cover owner from Theorem 7.9 after the standard coercion from natural weights
and capacity to real data. -/
abbrev knapsack_cover_excess
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n)) : ℝ :=
  flow_cover_excess (fun i ↦ (a i : ℝ)) (b : ℝ) C

/-- Expanding `knapsack_cover_excess a b C` recovers the Chapter 7 flow-cover excess on the
coerced knapsack data. -/
theorem knapsack_cover_excess_eq_flow_cover_excess
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n)) :
    knapsack_cover_excess a b C =
      flow_cover_excess (fun i ↦ (a i : ℝ)) (b : ℝ) C :=
  rfl

namespace IsMinimalKnapsackCover

/-- A minimal knapsack cover becomes a flow cover after coercing the weights and capacity to the
single-node flow-cover setting. -/
theorem toIsFlowCover
    {a : Fin n → ℕ} {b : ℕ} {C : Finset (Fin n)}
    (hC : IsMinimalKnapsackCover a b C) :
    IsFlowCover (fun i ↦ (a i : ℝ)) (b : ℝ) C := by
  refine ⟨?_⟩
  exact_mod_cast hC.sum_gt_capacity

end IsMinimalKnapsackCover

/-- Helper for Example 7.10: substituting `y_j = a_j x_j` sends any binary knapsack point to the
associated single-node flow set. -/
theorem knapsack_point_mem_single_node_flow
    (a : Fin n → ℕ) (b : ℕ)
    (x : Fin n → ℝ)
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ)) :
    (x, fun j ↦ (a j : ℝ) * x j) ∈
      single_node_flow_set (fun j ↦ (a j : ℝ)) (b : ℝ) := by
  rw [mem_single_node_flow_set_iff]
  rcases (mem_zero_one_knapsack_set_iff (fun i ↦ (a i : ℝ)) (b : ℝ) x).mp hx with
      ⟨hx_binary, hx_capacity⟩
  refine ⟨hx_binary, ?_, ?_, ?_⟩
  · -- Binary knapsack points make the substituted flow nonnegative coordinatewise.
    intro j
    rcases hx_binary j with hzero | hone
    · simp [hzero]
    · simp [hone]
  · -- The single-node capacity row is exactly the original knapsack inequality.
    simpa using hx_capacity
  · -- The upper bounds hold at equality after the substitution `y_j = a_j x_j`.
    intro j
    exact le_rfl

/-- For a minimal knapsack cover, each selected weight is at least the corresponding flow-cover
excess `λ = ∑_{j ∈ C} a_j - b`. -/
theorem minimal_knapsack_cover_excess_le_weight
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (j : Fin n) (hj : j ∈ C) :
    knapsack_cover_excess a b C ≤ a j := by
  -- Rewrite the full cover sum as the erased sum plus the selected weight.
  have hsum_le : C.sum a ≤ b + a j := by
    calc
      C.sum a = (C.erase j).sum a + a j := by
        rw [(Finset.sum_erase_add (s := C) (a := j) (f := a) hj).symm]
      _ ≤ b + a j := Nat.add_le_add_right (hC.erase_sum_le j hj) (a j)
  have hsum_le_real : (∑ i ∈ C, (a i : ℝ)) ≤ (b : ℝ) + a j := by
    exact_mod_cast hsum_le
  -- Rearranging gives the desired comparison between the excess and `a_j`.
  rw [knapsack_cover_excess_eq_flow_cover_excess, flow_cover_excess_eq_sum_sub]
  linarith

/-- Example 7.10. If `C` is a minimal cover for the `0,1` knapsack set
`K = {x ∈ {0,1}^n | ∑ j, a j * x j ≤ b}`, then substituting `y_j = a_j x_j` in the flow-cover
inequality yields the specialized valid inequality
`∑ j ∈ C, a j * x j + ∑ j ∈ C, (a j - λ) * (1 - x j) ≤ b`, where
`λ = ∑ j ∈ C, a j - b`. -/
theorem example_7_10_flow_cover_specialization
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (x : Fin n → ℝ)
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ)) :
    C.sum (fun j ↦ a j * x j) +
        C.sum (fun j ↦
          (a j - knapsack_cover_excess a b C) * (1 - x j)) ≤
      b := by
  -- Move the knapsack point onto the single-node flow face used in Theorem 7.9.
  have hPoint : (x, fun j ↦ (a j : ℝ) * x j) ∈
      single_node_flow_set (fun j ↦ (a j : ℝ)) (b : ℝ) :=
    knapsack_point_mem_single_node_flow a b x hx
  have hFlow :
      flow_cover_value (fun i ↦ (a i : ℝ)) (b : ℝ) C
        (x, fun j ↦ (a j : ℝ) * x j) ≤ b := by
    -- Apply the valid flow-cover inequality to the substituted point.
    exact single_node_flow_cover_inequality_valid
      (a := fun i ↦ (a i : ℝ))
      (b := (b : ℝ))
      (C := C)
      (ha_nonneg := fun i ↦ by
        have hnonneg : (0 : ℝ) ≤ (a i : ℝ) := by
          exact_mod_cast Nat.zero_le (a i)
        exact hnonneg)
      (hC := hC.toIsFlowCover)
      (p := (x, fun j ↦ (a j : ℝ) * x j))
      hPoint
  rw [flow_cover_value_eq, ← knapsack_cover_excess_eq_flow_cover_excess a b C] at hFlow
  -- Minimality makes every coefficient `a_j - λ` nonnegative, so the `max` terms disappear.
  have hMaxSum :
      (∑ j ∈ C, max ((a j : ℝ) - knapsack_cover_excess a b C) 0 * (1 - x j)) =
        C.sum (fun j ↦ (a j - knapsack_cover_excess a b C) * (1 - x j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hcoeff : 0 ≤ (a j : ℝ) - knapsack_cover_excess a b C := by
      exact sub_nonneg.mpr (minimal_knapsack_cover_excess_le_weight a b C hC j hj)
    simp [max_eq_left hcoeff]
  rw [hMaxSum] at hFlow
  simpa using hFlow

/-- Helper for Example 7.10: the specialized flow-cover left-hand side rearranges to the
capacity plus the cover-excess times the cover-gap. -/
theorem specialized_flow_cover_lhs_eq_capacity_add_excess_gap
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (x : Fin n → ℝ) :
    C.sum (fun j ↦ a j * x j) +
        C.sum (fun j ↦
          (a j - knapsack_cover_excess a b C) * (1 - x j)) =
      (b : ℝ) + knapsack_cover_excess a b C * (C.sum x - cover_inequality_rhs C) := by
  let lam : ℝ := knapsack_cover_excess a b C
  have hsum :
      (∑ j ∈ C, (a j : ℝ)) = (b : ℝ) + lam := by
    -- Rewrite the excess to the defining sum-minus-capacity form.
    rw [show lam = flow_cover_excess (fun i ↦ (a i : ℝ)) (b : ℝ) C by
      rfl]
    rw [flow_cover_excess_eq_sum_sub]
    ring
  -- First merge the two sums so each cover index contributes a single affine term.
  calc
    C.sum (fun j ↦ a j * x j) +
        C.sum (fun j ↦ (a j - knapsack_cover_excess a b C) * (1 - x j))
      = C.sum (fun j ↦ a j * x j) +
          C.sum (fun j ↦ (a j - lam) * (1 - x j)) := by
          simp [lam]
    _ = C.sum (fun j ↦ (a j : ℝ) * x j + (((a j : ℝ) - lam) * (1 - x j))) := by
          rw [← Finset.sum_add_distrib]
    _ = C.sum (fun j ↦ ((a j : ℝ) - lam) + lam * x j) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    _ = (∑ j ∈ C, ((a j : ℝ) - lam)) + ∑ j ∈ C, lam * x j := by
          rw [Finset.sum_add_distrib]
    _ = ((∑ j ∈ C, (a j : ℝ)) - (C.card : ℝ) * lam) + lam * C.sum x := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
          simp
    _ = ((b : ℝ) + lam - (C.card : ℝ) * lam) + lam * C.sum x := by
          rw [hsum]
    _ = (b : ℝ) + lam * (C.sum x - cover_inequality_rhs C) := by
          rw [cover_inequality_rhs_eq]
          ring

/-- Helper for Example 7.10: a minimal cover has strictly positive cover excess. -/
theorem minimal_knapsack_cover_excess_pos
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C) :
    0 < knapsack_cover_excess a b C := by
  have hsum_gt : (b : ℝ) < ∑ j ∈ C, (a j : ℝ) := by
    exact_mod_cast hC.sum_gt_capacity
  -- The excess is exactly `∑_{j ∈ C} a_j - b`, so positivity is the cover inequality itself.
  rw [knapsack_cover_excess_eq_flow_cover_excess, flow_cover_excess_eq_sum_sub]
  linarith

/-- Example 7.10. For a minimal knapsack cover, the specialized flow-cover inequality recovers
the usual cover inequality `∑ j ∈ C, x j ≤ |C| - 1`, stated with the chapter's canonical
right-hand side owner `cover_inequality_rhs C`. -/
theorem example_7_10_cover_inequality
    (a : Fin n → ℕ) (b : ℕ) (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (x : Fin n → ℝ)
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ)) :
    C.sum x ≤ cover_inequality_rhs C := by
  have hSpecial := example_7_10_flow_cover_specialization a b C hC x hx
  rw [specialized_flow_cover_lhs_eq_capacity_add_excess_gap a b C x] at hSpecial
  by_contra hCover
  -- A strict violation of the cover inequality makes the excess term strictly positive.
  have hGap : 0 < C.sum x - cover_inequality_rhs C := by
    exact sub_pos.mpr (lt_of_not_ge hCover)
  have hExcess :
      0 < knapsack_cover_excess a b C * (C.sum x - cover_inequality_rhs C) := by
    exact mul_pos (minimal_knapsack_cover_excess_pos a b C hC) hGap
  linarith

end Example710

namespace SaturatedFlow

/-- The tight points of a linear bound on a convex hull are generated by tight generators. -/
theorem hull_tight {E : Type} [AddCommGroup E] [Module ℝ E] (S : Set E) (L : E →ₗ[ℝ] ℝ)
    (d : ℝ) (hv : ∀ x ∈ S, L x ≤ d) :
    ∀ x ∈ convexHull ℝ S, L x ≤ d ∧ (L x = d → x ∈ convexHull ℝ {z ∈ S | L z = d}) := by
  let F := {z ∈ S | L z = d}
  let T := {x | L x ≤ d ∧ (L x = d → x ∈ convexHull ℝ F)}
  have hS : S ⊆ T := fun x hx => ⟨hv x hx, fun h => subset_convexHull ℝ F ⟨hx,h⟩⟩
  have hT : Convex ℝ T := by
    rintro x ⟨hx,ht⟩ y ⟨hy,hu⟩ r s hr hs h
    by_cases hr0 : r = 0
    · have hs1 : s = 1 := by linarith
      simpa [hr0,hs1] using (show y ∈ T from ⟨hy,hu⟩)
    by_cases hs0 : s = 0
    · have hr1 : r = 1 := by linarith
      simpa [hs0,hr1] using (show x ∈ T from ⟨hx,ht⟩)
    have e : L (r • x + s • y) = r * L x + s * L y := by simp
    have ub : L (r • x + s • y) ≤ d := by
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy hs, congrArg (· * d) h]
    refine ⟨ub, fun he => ?_⟩
    have ex : L x = d := by
      by_contra hh
      nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx hh) (lt_of_le_of_ne hr (Ne.symm hr0)),
        mul_le_mul_of_nonneg_left hy hs,congrArg (· * d) h]
    have ey : L y = d := by
      by_contra hh
      nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hy hh) (lt_of_le_of_ne hs (Ne.symm hs0)),
        mul_le_mul_of_nonneg_left hx hr,congrArg (· * d) h]
    exact convex_convexHull ℝ F (ht ex) (hu ey) hr hs h
  exact fun _ hx => convexHull_min hS hT hx

variable {n : ℕ} (a : Fin n → ℝ) (b : ℝ)

def embed : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun x := (x,fun j => a j * x j)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by ext <;> simp <;> ring

def gap : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := ∑ i, (p.2 i - a i * p.1 i)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  map_smul' r x := by
    simp only [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring

def face := {p ∈ convexHull ℝ (single_node_flow_set a b) | ∀ i, p.2 i = a i * p.1 i}

/-- The saturated face is exactly the image under a linear embedding. Its inverse
is projection onto the first factor. Both formulas work for arbitrary real capacities. -/
theorem isomorphism (ha : ∀ i, 0 ≤ a i) :
    IsExposed ℝ (convexHull ℝ (single_node_flow_set a b)) (face a b) ∧
    embed a '' zero_one_knapsack_polytope a b = face a b ∧
    Function.LeftInverse Prod.fst (embed a) ∧ ∀ p ∈ face a b, embed a p.1 = p := by
  let S := single_node_flow_set a b
  have hv : ∀ p ∈ S, gap a p ≤ 0 := by
    intro p hp
    exact Finset.sum_nonpos (s := Finset.univ) fun i _ => sub_nonpos.mpr (hp.2.2.2 i)
  have hg : {p ∈ S | gap a p = 0} = embed a '' zero_one_knapsack_set a b := by
    ext p
    constructor
    · rintro ⟨hp,he⟩
      have ht : p.2 = fun i => a i * p.1 i := by
        funext i
        exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ)
          (fun k _ => sub_nonpos.mpr (hp.2.2.2 k))).mp he i (Finset.mem_univ i))
      refine ⟨p.1,⟨hp.1,?_⟩,Prod.ext rfl ht.symm⟩
      simpa [ht] using hp.2.2.1
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨hx.1,?_,hx.2,fun _ => le_rfl⟩,by simp [gap,embed]⟩
      intro i
      exact mul_nonneg (ha i) (by rcases hx.1 i with h|h <;> simp [h])
  have h := hull_tight S (gap a) 0 hv
  have eq : {p ∈ convexHull ℝ S | gap a p = 0} = embed a '' zero_one_knapsack_polytope a b := by
    rw [zero_one_knapsack_polytope_eq_convexHull,LinearMap.image_convexHull,← hg]
    refine Set.Subset.antisymm (fun p hp => (h p hp.1).2 hp.2) ?_
    intro p hp
    refine ⟨convexHull_mono (fun x hx => hx.1) hp,?_⟩
    rw [hg,← LinearMap.image_convexHull] at hp
    obtain ⟨x,_,rfl⟩ := hp
    simp [gap,embed]
  have hface : face a b = {p ∈ convexHull ℝ S | gap a p = 0} := by
    refine Set.Subset.antisymm (fun p hp => ⟨hp.1,by simp [gap,hp.2]⟩) ?_
    intro p hp
    have hs := hp.1
    rw [eq] at hp
    obtain ⟨x,_,rfl⟩ := hp
    exact ⟨hs,fun i => rfl⟩
  refine ⟨?_,(hface.trans eq).symm,fun _ => rfl,fun p hp => Prod.ext rfl (funext hp.2).symm⟩
  rw [hface]
  rintro ⟨x,hx,ht⟩
  exact ⟨_,FlowCover79.separatorEqualitySet_eq_toExposed_of_mem (fun p hp => (h p hp).1) hx ht⟩

end SaturatedFlow
