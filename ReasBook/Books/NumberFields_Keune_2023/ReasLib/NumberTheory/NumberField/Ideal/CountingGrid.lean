/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open Filter Asymptotics Topology

namespace NumberField.Ideal

set_option maxHeartbeats 1600000 in
private lemma nonpos_of_eventually_le_dilation
    (g : ℕ → ℝ) (q : ℕ) (hq : 2 ≤ q)
    (hlim : Tendsto g atTop (𝓝 0))
    (hstep : ∀ᶠ n : ℕ in atTop, g n ≤ g (q * n)) :
    ∀ᶠ n : ℕ in atTop, g n ≤ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hlarge : ∀ k : ℕ, ∃ m : ℕ, n ≤ m ∧ k ≤ m ∧ g n ≤ g m := by
    intro k
    induction k with
    | zero =>
        exact ⟨n, le_rfl, Nat.zero_le n, le_rfl⟩
    | succ k ih =>
        obtain ⟨m, hnm, hkm, hgm⟩ := ih
        have hm0 : 0 < m := lt_of_lt_of_le hn0 hnm
        have hmul : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq
        have hlt : m < q * m := by omega
        exact ⟨q * m, hnm.trans hlt.le, by omega,
          hgm.trans (hN m (hn.trans hnm))⟩
  by_contra! hpos
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hpos))
  obtain ⟨m, _, hKm, hgm⟩ := hlarge K
  exact (not_lt_of_ge hgm) (hK m hKm)

set_option maxHeartbeats 1600000 in
lemma rate_of_dilation
    (A : ℕ → ℝ) (κ : ℝ) (d : ℕ) (hd : 0 < d)
    (hlim : Tendsto (fun n : ℕ => A n / (n : ℝ)) atTop (𝓝 κ))
    (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ᶠ n : ℕ in atTop,
      |A (2 ^ d * n) - (2 : ℝ) ^ d * A n| ≤
        B * (n : ℝ) ^ (1 - 1 / (d : ℝ))) :
    (fun n : ℕ => A n - κ * n) =O[atTop]
      (fun n => (n : ℝ) ^ (1 - 1 / (d : ℝ))) := by
  let q : ℕ := 2 ^ d
  let t : ℝ := -(1 / (d : ℝ))
  let g : ℕ → ℝ := fun n =>
    |A n / (n : ℝ) - κ| - 2 * B * (n : ℝ) ^ t
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq : 2 ≤ q := by
    unfold q
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [he, pow_succ]
    have hepos : 0 < (2 : ℕ) ^ e := by positivity
    omega
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have hqcast : (q : ℝ) = (2 : ℝ) ^ d := by simp [q]
  have ht : (d : ℝ) * t = -1 := by
    dsimp [t]
    field_simp
  have hscale : (q : ℝ) ^ t = 1 / 2 := by
    rw [hqcast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ht,
      Real.rpow_neg_one]
    norm_num
  have hexp (n : ℕ) (hn : 0 < (n : ℝ)) :
      (n : ℝ) ^ (1 - 1 / (d : ℝ)) = (n : ℝ) * (n : ℝ) ^ t := by
    rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ t) atTop (𝓝 0) := by
    have hp : 0 < 1 / (d : ℝ) := by positivity
    simpa only [t, Function.comp_def] using
      (tendsto_rpow_neg_atTop hp).comp
        (tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hglim : Tendsto g atTop (𝓝 0) := by
    have h₁ := (hlim.sub_const κ).abs
    have h₂ := hpow.const_mul (2 * B)
    simpa [g] using h₁.sub h₂
  have hgstep : ∀ᶠ n : ℕ in atTop, g n ≤ g (q * n) := by
    filter_upwards [hstep, eventually_gt_atTop (0 : ℕ)] with n hs hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < (q : ℝ) * (n : ℝ) := mul_pos hqpos hnR
    change |A (q * n) - (2 : ℝ) ^ d * A n| ≤
      B * (n : ℝ) ^ (1 - 1 / (d : ℝ)) at hs
    rw [← hqcast, hexp n hnR] at hs
    have hdiff :
        |A n / (n : ℝ) - A (q * n) / ((q : ℝ) * (n : ℝ))| ≤
          B * (n : ℝ) ^ t := by
      have heq : A n / (n : ℝ) - A (q * n) / ((q : ℝ) * (n : ℝ)) =
          -(A (q * n) - (q : ℝ) * A n) / ((q : ℝ) * (n : ℝ)) := by
        field_simp
        ring
      rw [heq, abs_div, abs_neg, abs_of_pos hden, div_le_iff₀ hden]
      have hnonneg : 0 ≤ B * ((n : ℝ) * (n : ℝ) ^ t) := by positivity
      calc
        |A (q * n) - (q : ℝ) * A n| ≤
            B * ((n : ℝ) * (n : ℝ) ^ t) := hs
        _ ≤ B * ((n : ℝ) * (n : ℝ) ^ t) * (q : ℝ) :=
          le_mul_of_one_le_right hnonneg (by linarith)
        _ = B * (n : ℝ) ^ t * ((q : ℝ) * (n : ℝ)) := by ring
    have htri :
        |A n / (n : ℝ) - κ| ≤
          |A n / (n : ℝ) - A (q * n) / ((q : ℝ) * (n : ℝ))| +
          |A (q * n) / ((q : ℝ) * (n : ℝ)) - κ| := by
      calc
        |A n / (n : ℝ) - κ| =
            |(A n / (n : ℝ) - A (q * n) / ((q : ℝ) * (n : ℝ))) +
              (A (q * n) / ((q : ℝ) * (n : ℝ)) - κ)| := by
                congr 1
                ring
        _ ≤ _ := abs_add_le _ _
    dsimp only [g]
    rw [Nat.cast_mul, Real.mul_rpow hqpos.le hnR.le, hscale]
    linarith only [htri, hdiff]
  have hgnonpos : ∀ᶠ n : ℕ in atTop, g n ≤ 0 :=
    nonpos_of_eventually_le_dilation g q hq hglim hgstep
  refine Asymptotics.IsBigO.of_bound (2 * B) ?_
  filter_upwards [hgnonpos, eventually_gt_atTop (0 : ℕ)] with n hg hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbound : |A n / (n : ℝ) - κ| ≤ 2 * B * (n : ℝ) ^ t := by
    dsimp only [g] at hg
    exact sub_nonpos.mp hg
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos hnR (1 - 1 / (d : ℝ))),
    hexp n hnR]
  calc
    |A n - κ * (n : ℝ)| = |(A n / (n : ℝ) - κ) * (n : ℝ)| := by
      rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
    _ = |A n / (n : ℝ) - κ| * (n : ℝ) := by
      rw [abs_mul, abs_of_pos hnR]
    _ ≤ (2 * B * (n : ℝ) ^ t) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hbound hnR.le
    _ = 2 * B * ((n : ℝ) * (n : ℝ) ^ t) := by ring

end NumberField.Ideal

open Set Metric
open scoped NNReal

namespace NumberField.LatticeEstimate

def Thin {E : Type*} [MetricSpace E] (s : Set E) (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n → ∃ t : Finset E,
    t.card ≤ B * n ^ k ∧
    ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ (B : ℝ) / n

lemma Thin.mono {E : Type*} [MetricSpace E] {s t : Set E} {k : ℕ}
    (h : Thin t k) (hst : s ⊆ t) : Thin s k := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨u, hu, hcover⟩ := hB n hn
  exact ⟨u, hu, fun x hx => hcover x (hst hx)⟩

set_option maxHeartbeats 1600000 in
lemma Thin.union {E : Type*} [MetricSpace E] {s t : Set E} {k : ℕ}
    (hs : Thin s k) (ht : Thin t k) : Thin (s ∪ t) k := by
  classical
  obtain ⟨B, hB⟩ := hs
  obtain ⟨C, hC⟩ := ht
  refine ⟨B + C, ?_⟩
  intro n hn
  obtain ⟨u, hu, huc⟩ := hB n hn
  obtain ⟨v, hv, hvc⟩ := hC n hn
  refine ⟨u ∪ v, ?_, ?_⟩
  · calc
      (u ∪ v).card ≤ u.card + v.card := Finset.card_union_le u v
      _ ≤ B * n ^ k + C * n ^ k := Nat.add_le_add hu hv
      _ = (B + C) * n ^ k := (Nat.add_mul B C (n ^ k)).symm
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, hxy⟩ := huc x hx
      refine ⟨y, Finset.mem_union.mpr (Or.inl hy), hxy.trans ?_⟩
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_add_right B C
    · obtain ⟨y, hy, hxy⟩ := hvc x hx
      refine ⟨y, Finset.mem_union.mpr (Or.inr hy), hxy.trans ?_⟩
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_add_left C B

set_option maxHeartbeats 1600000 in
lemma thin_iUnion {E : Type*} [MetricSpace E] {ι : Type*} [Finite ι]
    {k : ℕ} (s : ι → Set E) (h : ∀ i, Thin (s i) k) :
    Thin (⋃ i, s i) k := by
  classical
  letI := Fintype.ofFinite ι
  have hfin : ∀ a : Finset ι, Thin (⋃ i ∈ a, s i) k := by
    intro a
    induction a using Finset.induction_on with
    | empty =>
        refine ⟨0, ?_⟩
        intro n hn
        exact ⟨∅, by simp, by simp⟩
    | @insert i a hi ih =>
        apply ((h i).union ih).mono
        intro x hx
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hj, hxj⟩ := Set.mem_iUnion.mp hxj
        rcases Finset.mem_insert.mp hj with hji | hja
        · subst j
          exact Or.inl hxj
        · exact Or.inr (Set.mem_iUnion.mpr
            ⟨j, Set.mem_iUnion.mpr ⟨hja, hxj⟩⟩)
  simpa using hfin Finset.univ

set_option maxHeartbeats 1600000 in
lemma thin_singleton {E : Type*} [MetricSpace E] (x : E) (k : ℕ) :
    Thin {x} k := by
  classical
  refine ⟨1, ?_⟩
  intro n hn
  refine ⟨{x}, ?_, ?_⟩
  · simp only [Finset.card_singleton, one_mul]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hn.ne')
  · intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    refine ⟨x, Finset.mem_singleton_self x, ?_⟩
    rw [dist_self]
    positivity

set_option maxHeartbeats 1600000 in
/-- Two nonnegative real numbers in the same floor-grid cell are at
    distance at most the reciprocal of the grid resolution. -/
private lemma dist_le_of_floor_grid_eq {x y : ℝ} {n : ℕ}
    (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : ⌊x * (n : ℝ)⌋₊ = ⌊y * (n : ℝ)⌋₊) :
    dist x y ≤ 1 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hxl : (⌊x * (n : ℝ)⌋₊ : ℝ) ≤ x * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hx hn'.le)
  have hyl : (⌊y * (n : ℝ)⌋₊ : ℝ) ≤ y * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hy hn'.le)
  have hxu : x * (n : ℝ) < (⌊x * (n : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hyu : y * (n : ℝ) < (⌊y * (n : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [heq] at hxl hxu
  rw [Real.dist_eq, abs_le, ← neg_div,
    div_le_iff₀ hn', le_div_iff₀ hn']
  constructor <;> rw [sub_mul] <;> linarith

set_option maxHeartbeats 1600000 in
/-- The floor-grid index of a point of the unit interval has at most
    `n + 1` possible values, including the upper endpoint. -/
private lemma floor_grid_lt_succ (x : ℝ) (n : ℕ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ⌊x * (n : ℝ)⌋₊ < n + 1 := by
  have h : (⌊x * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by
    calc
      (⌊x * (n : ℝ)⌋₊ : ℝ) ≤ x * (n : ℝ) :=
        Nat.floor_le (mul_nonneg hx0 (by positivity))
      _ ≤ 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hx1 (by positivity)
      _ = (n : ℝ) := one_mul _
  apply Nat.lt_succ_of_le
  exact_mod_cast h

set_option maxHeartbeats 1600000 in
lemma thin_face {E : Type*} [MetricSpace E] {ι : Type*} [Fintype ι]
    (i : ι) (c : ℝ) (f : (ι → ℝ) → E) {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    Thin (f '' {x : ι → ℝ | x ∈ Set.Icc 0 1 ∧ x i = c})
      (Fintype.card ι - 1) := by
  classical
  let A : Set (ι → ℝ) :=
    {x : ι → ℝ | x ∈ Set.Icc 0 1 ∧ x i = c}
  let u : Finset ι := Finset.univ.erase i
  let d : ℕ := Fintype.card ι - 1
  have hu : u.card = d := by
    change (Finset.univ.erase i).card = Fintype.card ι - 1
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  obtain ⟨M, hM⟩ := exists_nat_gt (L : ℝ)
  let B : ℕ := 2 ^ d + M
  have hBcard : 2 ^ d ≤ B := Nat.le_add_right _ _
  have hBL : (L : ℝ) ≤ (B : ℝ) := by
    have hMB : M ≤ B := Nat.le_add_left _ _
    exact hM.le.trans (by exact_mod_cast hMB)
  change Thin (f '' A) d
  refine ⟨B, ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  -- The grid only records coordinates other than i.
  let G := ↥u → Fin (n + 1)
  let grid : A → G := fun x j =>
    ⟨⌊x.val j.val * (n : ℝ)⌋₊,
      floor_grid_lt_succ (x.val j.val) n
        (x.property.1.1 j.val) (x.property.1.2 j.val)⟩
  -- Restrict to realized codes, so representatives always exist.
  let R : Set G := Set.range grid
  letI : Fintype R := Fintype.ofFinite R
  have hex : ∀ r : R, ∃ a : A, grid a = r.val := by
    intro r
    exact r.property
  choose rep hrep using hex
  let sample : R → E := fun r => f (rep r).val
  let t : Finset E := Finset.univ.image sample
  -- Cardinality of the full grid.
  have hG : Fintype.card G = (n + 1) ^ d := by
    simp [G, hu]
  have hR : Fintype.card R ≤ Fintype.card G :=
    Fintype.card_le_of_injective (fun r : R => r.val)
      (fun _ _ h => Subtype.ext h)
  have ht : t.card ≤ B * n ^ d := by
    calc
      t.card ≤ (Finset.univ : Finset R).card :=
        Finset.card_image_le
      _ = Fintype.card R := Finset.card_univ
      _ ≤ Fintype.card G := hR
      _ = (n + 1) ^ d := hG
      _ ≤ (2 * n) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      _ = 2 ^ d * n ^ d := mul_pow 2 n d
      _ ≤ B * n ^ d := Nat.mul_le_mul_right (n ^ d) hBcard
  refine ⟨t, ht, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hz
  let a : A := ⟨x, hx⟩
  let r : R := ⟨grid a, ⟨a, rfl⟩⟩
  let b : A := rep r
  have hgrid : grid a = grid b := (hrep r).symm
  have hmem : sample r ∈ t := by
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  refine ⟨sample r, hmem, ?_⟩
  -- Equal codes control the free coordinates; the remaining coordinate
  -- is identical because both representatives belong to the face.
  have hab : dist a.val b.val ≤ 1 / (n : ℝ) := by
    apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))).2
    intro j
    by_cases hji : j = i
    · subst j
      rw [a.property.2, b.property.2, dist_self]
      positivity
    · have hj : j ∈ u :=
        Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      let j' : ↥u := ⟨j, hj⟩
      have hcode : grid a j' = grid b j' := congrFun hgrid j'
      have hfloor : ⌊a.val j * (n : ℝ)⌋₊ =
          ⌊b.val j * (n : ℝ)⌋₊ :=
        congrArg Fin.val hcode
      exact dist_le_of_floor_grid_eq hn
        (a.property.1.1 j) (b.property.1.1 j) hfloor
  change dist (f a.val) (f b.val) ≤ (B : ℝ) / (n : ℝ)
  calc
    dist (f a.val) (f b.val)
        ≤ (L : ℝ) * dist a.val b.val := by
          apply hf.dist_le_mul <;>
            first | exact a.property.1 | exact b.property.1
    _ ≤ (L : ℝ) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    _ = (L : ℝ) / (n : ℝ) := by
      rw [← mul_div_assoc, mul_one]
    _ ≤ (B : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hBL hn'.le

end NumberField.LatticeEstimate

noncomputable section

namespace NumberField.LatticeEstimate

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : Submodule ℤ E) [Module.Free ℤ L] [Module.Finite ℤ L]

abbrev HalfQuot (L : Submodule ℤ E) :=
  L ⧸ (nsmulAddMonoidHom (α := L) 2).range

lemma half_card : Nat.card (HalfQuot L) = 2 ^ finrank ℤ L := by
  simpa only [HalfQuot, AddSubgroup.index] using
    (AddSubgroup.index_range_nsmul L 2)

def offset (q : HalfQuot L) : E :=
  (2 : ℝ)⁻¹ • ((Quotient.out q : L) : E)

private def halfMap (p : Σ _q : HalfQuot L, L) : L :=
  (2 : ℕ) • p.2 + (Quotient.out p.1 : L)

omit [NormedSpace ℝ E] [Module.Free ℤ L] [Module.Finite ℤ L] in
private lemma halfMap_proj (q : HalfQuot L) (l : L) :
    QuotientAddGroup.mk' (nsmulAddMonoidHom (α := L) 2).range
      (halfMap L ⟨q, l⟩) = q := by
  let H := (nsmulAddMonoidHom (α := L) 2).range
  have h : QuotientAddGroup.mk' H ((2 : ℕ) • l) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨l, rfl⟩
  change QuotientAddGroup.mk' H
    ((2 : ℕ) • l + (Quotient.out q : L)) = q
  rw [map_add, h, zero_add]
  exact Quotient.out_eq q

set_option maxHeartbeats 1600000 in
omit [Module.Free ℤ L] [Module.Finite ℤ L] in
private lemma halfMap_scale (q : HalfQuot L) (l : L) :
    (2 : ℝ)⁻¹ • ((halfMap L ⟨q, l⟩ : L) : E) =
      (l : E) + offset L q := by
  change (2 : ℝ)⁻¹ •
    (((2 : ℕ) • l + (Quotient.out q : L) : L) : E) =
      (l : E) + (2 : ℝ)⁻¹ • ((Quotient.out q : L) : E)
  rw [two_smul, Submodule.coe_add, Submodule.coe_add, smul_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

set_option maxHeartbeats 1600000 in
private lemma halfMap_bijective : Function.Bijective (halfMap L) := by
  constructor
  · rintro ⟨q, l⟩ ⟨r, m⟩ h
    have hq : q = r := by
      calc
        q = QuotientAddGroup.mk'
            (nsmulAddMonoidHom (α := L) 2).range
            (halfMap L ⟨q, l⟩) := (halfMap_proj L q l).symm
        _ = QuotientAddGroup.mk'
            (nsmulAddMonoidHom (α := L) 2).range
            (halfMap L ⟨r, m⟩) := congrArg _ h
        _ = r := halfMap_proj L r m
    subst r
    have hs := congrArg (fun x : L => (2 : ℝ)⁻¹ • (x : E)) h
    change (2 : ℝ)⁻¹ • ((halfMap L ⟨q, l⟩ : L) : E) =
      (2 : ℝ)⁻¹ • ((halfMap L ⟨q, m⟩ : L) : E) at hs
    rw [halfMap_scale, halfMap_scale] at hs
    have hl : l = m := Subtype.ext (add_right_cancel hs)
    subst m
    rfl
  · intro x
    let H := (nsmulAddMonoidHom (α := L) 2).range
    let q : HalfQuot L := QuotientAddGroup.mk' H x
    have he : QuotientAddGroup.mk' H (Quotient.out q : L) =
        QuotientAddGroup.mk' H x := by
      exact Quotient.out_eq q
    have hm : -(Quotient.out q : L) + x ∈ H :=
      QuotientAddGroup.eq.mp he
    obtain ⟨l, hl⟩ := hm
    change (2 : ℕ) • l = -(Quotient.out q : L) + x at hl
    refine ⟨⟨q, l⟩, ?_⟩
    change (2 : ℕ) • l + (Quotient.out q : L) = x
    rw [hl]
    abel

private def halfEquiv : (Σ _q : HalfQuot L, L) ≃ L :=
  Equiv.ofBijective (halfMap L) (halfMap_bijective L)

set_option maxHeartbeats 1600000 in
private def halfSubtypeEquiv (S : Set E) :
    (Σ q : HalfQuot L, {l : L // (l : E) + offset L q ∈ S}) ≃
      {p : (Σ _q : HalfQuot L, L) //
        (p.2 : E) + offset L p.1 ∈ S} where
  toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  invFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv := by
    rintro ⟨q, l, hl⟩
    rfl
  right_inv := by
    rintro ⟨⟨q, l⟩, hl⟩
    rfl

private def halfRestrictedEquiv (S : Set E) :
    (Σ q : HalfQuot L, {l : L // (l : E) + offset L q ∈ S}) ≃
      {l : L // (2 : ℝ)⁻¹ • (l : E) ∈ S} :=
  (halfSubtypeEquiv L S).trans
    ((halfEquiv L).subtypeEquiv (by
      rintro ⟨q, l⟩
      change ((l : E) + offset L q ∈ S) ↔
        ((2 : ℝ)⁻¹ • ((halfMap L ⟨q, l⟩ : L) : E) ∈ S)
      rw [halfMap_scale]))

set_option maxHeartbeats 1600000 in
lemma split_count [Fintype (HalfQuot L)] (S : Set E)
    (hfin : ∀ v : E, {l : L | (l : E) + v ∈ S}.Finite) :
    Nat.card {l : L // (2 : ℝ)⁻¹ • (l : E) ∈ S} =
      ∑ q : HalfQuot L, Nat.card {l : L // (l : E) + offset L q ∈ S} := by
  letI : ∀ q : HalfQuot L,
      Fintype {l : L // (l : E) + offset L q ∈ S} :=
    fun q => (hfin (offset L q)).fintype
  rw [← Nat.card_congr (halfRestrictedEquiv L S),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro q _
  exact Nat.card_eq_fintype_card.symm

end NumberField.LatticeEstimate

end
