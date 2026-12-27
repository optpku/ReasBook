/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingGrid
public import Mathlib.Algebra.Module.ZLattice.Basic

@[expose] public section

open Set Metric

namespace NumberField.LatticeEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 1600000 in
lemma finite_shift (L : Submodule ℤ E) [DiscreteTopology L]
    (S : Set E) (hs : Bornology.IsBounded S) (v : E) :
    {l : L | (l : E) + v ∈ S}.Finite := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨D, hD⟩ := hs.subset_closedBall v
  have hb : Bornology.IsBounded (closedBall (0 : E) D) :=
    Metric.isBounded_closedBall
  have hf := Metric.finite_isBounded_inter_isClosed
    DiscreteTopology.isDiscrete hb
    (AddSubgroup.isClosed_of_discrete (G := E) (H := L.toAddSubgroup))
  have hp := hf.preimage
    (f := fun l : L => (l : E)) Subtype.val_injective.injOn
  apply hp.subset
  intro l hl
  have hd : (l : E) + v ∈ closedBall v D := hD hl
  have hl' : (l : E) ∈ closedBall (0 : E) D := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right] at hd
    exact hd
  change _ ∈ _ ∩ _
  constructor <;> first | exact hl' | exact l.property

set_option maxHeartbeats 1600000 in
lemma uniform_ball_count (L : Submodule ℤ E) [DiscreteTopology L]
    (R : ℝ) :
    ∃ C : ℕ, ∀ x : E, {l : L | dist (l : E) x ≤ R}.ncard ≤ C := by
  let A : Set L := {l : L | dist (l : E) 0 ≤ 2 * R}
  have hA : A.Finite := by
    simpa only [A, add_zero, Metric.mem_closedBall] using
      (finite_shift L (closedBall (0 : E) (2 * R))
        Metric.isBounded_closedBall (0 : E))
  refine ⟨A.ncard, ?_⟩
  intro x
  let S : Set L := {l : L | dist (l : E) x ≤ R}
  change S.ncard ≤ A.ncard
  by_cases hS : S.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hS
    change dist (l₀ : E) x ≤ R at hl₀
    have hm : Set.MapsTo (fun l : L => l - l₀) S A := by
      intro l hl
      change dist (l : E) x ≤ R at hl
      change dist ((l - l₀ : L) : E) 0 ≤ 2 * R
      rw [Submodule.coe_sub, dist_zero_right, ← dist_eq_norm]
      calc
        dist (l : E) (l₀ : E) ≤ dist (l : E) x + dist x (l₀ : E) :=
          dist_triangle _ _ _
        _ ≤ R + R := add_le_add hl (by rwa [dist_comm])
        _ = 2 * R := (two_mul R).symm
    have hi : Set.InjOn (fun l : L => l - l₀) S := by
      intro a _ b _ hab
      exact sub_left_inj.mp hab
    exact Set.ncard_le_ncard_of_injOn (fun l : L => l - l₀) hm hi hA
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

set_option maxHeartbeats 1600000 in
lemma near_bound (L : Submodule ℤ E) [DiscreteTopology L]
    {s : Set E} {k : ℕ} (h : Thin s k) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      let t := {l : L | ∃ y ∈ s, dist (l : E) (r • y) ≤ R}
      t.Finite ∧ (t.ncard : ℝ) ≤ C * r ^ k := by
  classical
  obtain ⟨B, hB⟩ := h
  obtain ⟨M, hM⟩ := uniform_ball_count L (R + (B : ℝ))
  refine ⟨(B : ℝ) * (M : ℝ) * 2 ^ k, by positivity, ?_⟩
  intro r hr
  let t : Set L := {l : L | ∃ y ∈ s, dist (l : E) (r • y) ≤ R}
  change t.Finite ∧ (t.ncard : ℝ) ≤
    (B : ℝ) * (M : ℝ) * 2 ^ k * r ^ k
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let n : ℕ := ⌈r⌉₊
  have hrn : r ≤ (n : ℝ) := Nat.le_ceil r
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hr0 hrn
  have hn : 0 < n := by exact_mod_cast hn0
  have hn2 : (n : ℝ) ≤ 2 * r := by
    have hceil : (n : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
    linarith
  obtain ⟨u, hu, hcover⟩ := hB n hn
  let A : E → Set L := fun z =>
    {l : L | dist (l : E) (r • z) ≤ R + (B : ℝ)}
  have hAf : ∀ z : E, (A z).Finite := by
    intro z
    simpa only [A, add_zero, Metric.mem_closedBall] using
      (finite_shift L (closedBall (r • z) (R + (B : ℝ)))
        Metric.isBounded_closedBall (0 : E))
  let F : E → Finset L := fun z => (hAf z).toFinset
  have hFmem (z : E) (l : L) :
      l ∈ F z ↔ dist (l : E) (r • z) ≤ R + (B : ℝ) := by
    simp only [F, Set.Finite.mem_toFinset, A, Set.mem_setOf_eq]
  have hFcard (z : E) : (F z).card ≤ M := by
    have heq : (↑(F z) : Set L) = A z := by
      ext l
      exact hFmem z l
    rw [← Set.ncard_coe_finset, heq]
    exact hM (r • z)
  let U : Finset L := u.biUnion F
  have hsub : t ⊆ (↑U : Set L) := by
    intro l hl
    obtain ⟨y, hy, hly⟩ := hl
    obtain ⟨z, hz, hyz⟩ := hcover y hy
    have hscale : dist (r • y) (r • z) ≤ (B : ℝ) := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr0, ← dist_eq_norm]
      calc
        r * dist y z ≤ r * ((B : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hyz hr0.le
        _ ≤ (n : ℝ) * ((B : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hrn (by positivity)
        _ = (B : ℝ) := by field_simp
    have hlz : dist (l : E) (r • z) ≤ R + (B : ℝ) := by
      calc
        dist (l : E) (r • z) ≤
            dist (l : E) (r • y) + dist (r • y) (r • z) :=
          dist_triangle _ _ _
        _ ≤ R + (B : ℝ) := add_le_add hly hscale
    change l ∈ u.biUnion F
    exact Finset.mem_biUnion.mpr ⟨z, hz, (hFmem z l).mpr hlz⟩
  have hUcard : U.card ≤ B * n ^ k * M := by
    calc
      U.card ≤ ∑ z ∈ u, (F z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ u, M := Finset.sum_le_sum (fun z _ => hFcard z)
      _ = u.card * M := by simp
      _ ≤ B * n ^ k * M := Nat.mul_le_mul_right M hu
  have htcard : t.ncard ≤ B * n ^ k * M := by
    calc
      t.ncard ≤ (↑U : Set L).ncard :=
        Set.ncard_le_ncard hsub U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ B * n ^ k * M := hUcard
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  have htcard' : (t.ncard : ℝ) ≤
      (B : ℝ) * (n : ℝ) ^ k * (M : ℝ) := by
    exact_mod_cast htcard
  calc
    (t.ncard : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ k * (M : ℝ) := htcard'
    _ ≤ (B : ℝ) * (2 * r) ^ k * (M : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hn0.le hn2 k) (by positivity))
        (by positivity)
    _ = (B : ℝ) * (M : ℝ) * 2 ^ k * r ^ k := by
      rw [mul_pow]
      ring

end NumberField.LatticeEstimate

open Set Metric
open scoped Pointwise

namespace NumberField.LatticeEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

set_option maxHeartbeats 1600000 in
private lemma preconnected_meets_frontier
    {T S : Set E} (hT : IsPreconnected T)
    {x y : E} (hx : x ∈ T) (hy : y ∈ T)
    (hxs : x ∈ S) (hys : y ∉ S) :
    ∃ z ∈ T, z ∈ frontier S := by
  by_contra h
  have hi : ∀ z ∈ T, z ∈ closure S → z ∈ interior S := by
    intro z hz hzc
    by_contra hzi
    exact h ⟨z, hz, hzc, hzi⟩
  have hcover : T ⊆ interior S ∪ (closure S)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure S
    · exact Or.inl (hi z hz hzc)
    · exact Or.inr hzc
  have hx' : (T ∩ interior S).Nonempty :=
    ⟨x, hx, hi x hx (subset_closure hxs)⟩
  have hy' : (T ∩ (closure S)ᶜ).Nonempty := by
    refine ⟨y, hy, ?_⟩
    intro hyc
    exact hys (interior_subset (hi y hy hyc))
  obtain ⟨z, _, hzi, hzc⟩ :=
    hT (interior S) (closure S)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl hcover hx' hy'
  exact hzc (subset_closure (interior_subset hzi))

set_option maxHeartbeats 1600000 in
private lemma closedBall_meets_smul_frontier
    (S : Set E) {r : ℝ} (hr : r ≠ 0)
    (a : E) (R : ℝ) {x y : E}
    (hx : x ∈ closedBall a R) (hy : y ∈ closedBall a R)
    (hxs : x ∈ r • S) (hys : y ∉ r • S) :
    ∃ z ∈ frontier S, dist a (r • z) ≤ R := by
  let f : E → E := fun w => r⁻¹ • w
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_const.smul continuous_id
  have hleft : ∀ w : E, r • f w = w := by
    intro w
    simp only [f, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hfx : f x ∈ S := by
    obtain ⟨u, hu, rfl⟩ := hxs
    simpa only [f, smul_smul, inv_mul_cancel₀ hr, one_smul] using hu
  have hfy : f y ∉ S := by
    intro hyS
    exact hys ⟨f y, hyS, hleft y⟩
  have hconn : IsPreconnected (f '' closedBall a R) :=
    (convex_closedBall a R).isPreconnected.image f hf.continuousOn
  obtain ⟨z, hz, hzf⟩ :=
    preconnected_meets_frontier hconn
      (mem_image_of_mem f hx) (mem_image_of_mem f hy) hfx hfy
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨f w, hzf, ?_⟩
  rw [hleft, dist_comm]
  exact mem_closedBall.mp hw

set_option maxHeartbeats 1600000 in
private lemma abs_ncard_sub_le_of_union_cover
    {α : Type*} {A B T : Set α}
    (hA : A.Finite) (hB : B.Finite) (hT : T.Finite)
    (hAB : A ⊆ B ∪ T) (hBA : B ⊆ A ∪ T) :
    |(A.ncard : ℝ) - (B.ncard : ℝ)| ≤ (T.ncard : ℝ) := by
  have hab : A.ncard ≤ B.ncard + T.ncard :=
    (Set.ncard_le_ncard hAB (hB.union hT)).trans
      (Set.ncard_union_le B T)
  have hba : B.ncard ≤ A.ncard + T.ncard :=
    (Set.ncard_le_ncard hBA (hA.union hT)).trans
      (Set.ncard_union_le A T)
  have hab' : (A.ncard : ℝ) ≤ (B.ncard : ℝ) + (T.ncard : ℝ) := by
    exact_mod_cast hab
  have hba' : (B.ncard : ℝ) ≤ (A.ncard : ℝ) + (T.ncard : ℝ) := by
    exact_mod_cast hba
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
lemma shift_bound (S : Set E) (hs : Bornology.IsBounded S)
    {k : ℕ} (hb : Thin (frontier S) k) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      |(Nat.card {l : L // (l : E) + v ∈ r • S} : ℝ) -
        Nat.card {l : L // (l : E) ∈ r • S}| ≤ C * r ^ k := by
  classical
  obtain ⟨C, hC, hnear⟩ := near_bound L hb ‖v‖
  refine ⟨C, hC, ?_⟩
  intro r hr
  have hr0 : r ≠ 0 := by linarith
  let A : Set L := {l : L | (l : E) + v ∈ r • S}
  let B : Set L := {l : L | (l : E) ∈ r • S}
  let T : Set L :=
    {l : L | ∃ y ∈ frontier S, dist (l : E) (r • y) ≤ ‖v‖}
  have hbounded : Bornology.IsBounded (r • S) := hs.smul₀ r
  have hA : A.Finite := finite_shift L (r • S) hbounded v
  have hB : B.Finite := by
    simpa only [B, add_zero] using
      (finite_shift L (r • S) hbounded (0 : E))
  have hnear' : T.Finite ∧ (T.ncard : ℝ) ≤ C * r ^ k := by
    exact hnear r hr
  obtain ⟨hT, hcount⟩ := hnear'
  have hcenter : ∀ l : L, (l : E) ∈ closedBall (l : E) ‖v‖ := by
    intro l
    rw [mem_closedBall, dist_self]
    exact norm_nonneg v
  have hshift : ∀ l : L, (l : E) + v ∈ closedBall (l : E) ‖v‖ := by
    intro l
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hAB : A ⊆ B ∪ T := by
    intro l hl
    by_cases hlB : l ∈ B
    · exact Or.inl hlB
    · right
      exact closedBall_meets_smul_frontier S hr0 (l : E) ‖v‖
        (hshift l) (hcenter l) hl hlB
  have hBA : B ⊆ A ∪ T := by
    intro l hl
    by_cases hlA : l ∈ A
    · exact Or.inl hlA
    · right
      exact closedBall_meets_smul_frontier S hr0 (l : E) ‖v‖
        (hcenter l) (hshift l) hl hlA
  have hdiff : |(A.ncard : ℝ) - (B.ncard : ℝ)| ≤ C * r ^ k :=
    (abs_ncard_sub_le_of_union_cover hA hB hT hAB hBA).trans hcount
  exact hdiff

end NumberField.LatticeEstimate

open Module Set
open scoped Pointwise

namespace NumberField.LatticeEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
  [Module.Free ℤ L] [Module.Finite ℤ L]

set_option maxHeartbeats 1600000 in
lemma double_bound (S : Set E) (hs : Bornology.IsBounded S)
    {k : ℕ} (hb : Thin (frontier S) k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r →
      |(Nat.card {l : L // (l : E) ∈ (2 * r) • S} : ℝ) -
        (2 : ℝ) ^ finrank ℤ L *
          Nat.card {l : L // (l : E) ∈ r • S}| ≤ B * r ^ k := by
  classical
  letI : Finite (HalfQuot L) :=
    Nat.finite_of_card_ne_zero (by
      rw [half_card L]
      positivity)
  letI : Fintype (HalfQuot L) := Fintype.ofFinite (HalfQuot L)
  choose C hC hbound using
    (fun q : HalfQuot L => shift_bound L S hs hb (offset L q))
  refine ⟨∑ q : HalfQuot L, C q,
    Finset.sum_nonneg (fun q _ => hC q), ?_⟩
  intro r hr
  have hrs : Bornology.IsBounded (r • S) := hs.smul₀ r
  have hmem (x : E) : x ∈ (2 * r) • S ↔
      (2 : ℝ)⁻¹ • x ∈ r • S := by
    rw [mul_smul]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using hy
    · intro hx
      exact ⟨(2 : ℝ)⁻¹ • x, hx,
        smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0) x⟩
  have hcount :
      Nat.card {l : L // (l : E) ∈ (2 * r) • S} =
        ∑ q : HalfQuot L,
          Nat.card {l : L // (l : E) + offset L q ∈ r • S} := by
    simp_rw [hmem]
    exact split_count L (r • S) (finite_shift L (r • S) hrs)
  have hconst :
      (∑ _q : HalfQuot L,
        (Nat.card {l : L // (l : E) ∈ r • S} : ℝ)) =
      (2 : ℝ) ^ finrank ℤ L *
        Nat.card {l : L // (l : E) ∈ r • S} := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, half_card L]
    simp
  rw [hcount, Nat.cast_sum, ← hconst, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun q _ => hbound q r hr))

end NumberField.LatticeEstimate
