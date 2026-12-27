/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.SplittingFibers
public import NumberFields_Keune_2023.Ch8.Remark_8_89_DirichletDensity
public import NumberFields_Keune_2023.Ch8.Proposition_8_93

@[expose] public noncomputable section

namespace NumberField

open Filter Topology Module
open scoped NumberField

private theorem primeDirichletSeries_mono (K : Type*) [Field K] [NumberField K]
    {P Q : Set (Ideal (𝓞 K))} (hPQ : P ⊆ Q) {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries K P s ≤ primeDirichletSeries K Q s := by
  let i : P → Q := Set.inclusion hPQ
  have h := summable_inverse_absNorm_rpow K hs
  exact Summable.tsum_le_tsum_of_inj i (Set.inclusion_injective hPQ)
    (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ => le_rfl)
    (h.subtype P) (h.subtype Q)
set_option maxHeartbeats 1800000 in
private theorem primeDirichletSeries_union (K : Type*) [Field K] [NumberField K]
    {P Q : Set (Ideal (𝓞 K))} (hPQ : Disjoint P Q) {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries K (P ∪ Q) s =
      primeDirichletSeries K P s + primeDirichletSeries K Q s := by
  classical
  let f : Ideal (𝓞 K) → ℝ := fun p => (Ideal.absNorm p : ℝ) ^ (-s)
  have h : Summable f := summable_inverse_absNorm_rpow K hs
  change (∑' p : {I : Ideal (𝓞 K) // I ∈ P ∪ Q}, f p) = (∑' p : P, f p) + (∑' p : Q, f p)
  simp_rw [_root_.tsum_subtype]
  rw [Set.indicator_union_of_disjoint hPQ, (h.indicator P).tsum_add (h.indicator Q)]

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

set_option maxHeartbeats 1800000 in
lemma above_density : HasDirichletDensity L (aboveFull K L) 1 := by
  let A : Set (Ideal (𝓞 L)) := aboveFull K L
  let B : Set (Ideal (𝓞 L)) :=
    {q | q.IsMaximal ∧ q.ramificationIdx (𝓞 K) ≠ 1}
  let D : Set (Ideal (𝓞 L)) := B \ A
  let G : Set (Ideal (𝓞 L)) :=
    {q | q.IsMaximal ∧ q.inertiaDeg ℤ = 1}
  let M : Set (Ideal (𝓞 L)) := {q | q.IsMaximal}
  have hDfinite : D.Finite := by
    exact (finite_bad K L).subset (fun _ h => h.1)
  have hDmax : ∀ q ∈ D, q.IsMaximal := by
    intro q hq
    exact hq.1.1
  have hdisj : Disjoint A D := by
    refine Set.disjoint_left.mpr ?_
    intro q hqA hqD
    exact hqD.2 hqA
  have hsub : G ⊆ A ∪ D := by
    intro q hq
    by_cases hqA : q ∈ A
    · exact Or.inl hqA
    · have hqB : q ∈ B := (good_subset K L hq).resolve_left hqA
      exact Or.inr ⟨hqB, hqA⟩
  have hAM : A ⊆ M := by
    intro q hq
    exact hq.1
  have hG : Tendsto
      (fun s : ℝ => primeDirichletSeries L G s /
        primeDirichletSeries L M s)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    exact hasDirichletDensity_absoluteResidueClassDegree_eq_one L
  have hD : Tendsto
      (fun s : ℝ => primeDirichletSeries L D s /
        primeDirichletSeries L M s)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    exact hasDirichletDensity_zero_of_finite D hDmax hDfinite
  have hlower : Tendsto
      (fun s : ℝ => primeDirichletSeries L G s /
        primeDirichletSeries L M s -
        primeDirichletSeries L D s / primeDirichletSeries L M s)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [sub_zero] using hG.sub hD
  have hupper : Tendsto (fun _ : ℝ => (1 : ℝ))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 1,
      0 < primeDirichletSeries L M s := by
    exact (primeDirichletSeries_maximal_tendsto_atTop L).eventually
      (eventually_gt_atTop (0 : ℝ))
  change Tendsto
    (fun s : ℝ => primeDirichletSeries L A s /
      primeDirichletSeries L M s)
    (𝓝[>] (1 : ℝ)) (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hpos] with s hs hMs
    have hs' : 1 < s := hs
    have hmono := primeDirichletSeries_mono L hsub hs'
    rw [primeDirichletSeries_union L hdisj hs'] at hmono
    change primeDirichletSeries L G s / primeDirichletSeries L M s -
        primeDirichletSeries L D s / primeDirichletSeries L M s ≤
      primeDirichletSeries L A s / primeDirichletSeries L M s
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right hmono hMs.le
  · filter_upwards [self_mem_nhdsWithin, hpos] with s hs hMs
    have hs' : 1 < s := hs
    change primeDirichletSeries L A s / primeDirichletSeries L M s ≤ 1
    exact (div_le_one hMs).mpr (primeDirichletSeries_mono L hAM hs')

set_option maxHeartbeats 1800000 in
lemma full_density :
    HasDirichletDensity K (fullPrimes K L) (1 / (finrank K L : ℝ)) := by
  let MK : Set (Ideal (𝓞 K)) := {p | p.IsMaximal}
  let ML : Set (Ideal (𝓞 L)) := {q | q.IsMaximal}
  have hA : Tendsto
      (fun s : ℝ => primeDirichletSeries L (aboveFull K L) s /
        primeDirichletSeries L ML s)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    exact above_density K L
  have hL : Tendsto
      (fun s : ℝ => primeDirichletSeries L ML s /
        (-Real.log (s - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    exact tendsto_primeDirichletSeries_maximal_div_neg_log L
  have hK : Tendsto
      (fun s : ℝ => primeDirichletSeries K MK s /
        (-Real.log (s - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    exact tendsto_primeDirichletSeries_maximal_div_neg_log K
  have hlim : Tendsto
      (fun s : ℝ =>
        ((primeDirichletSeries L (aboveFull K L) s /
            primeDirichletSeries L ML s) *
          (primeDirichletSeries L ML s / (-Real.log (s - 1)))) /
          (primeDirichletSeries K MK s / (-Real.log (s - 1))) /
          (finrank K L : ℝ))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 / (finrank K L : ℝ))) := by
    simpa only [mul_one, div_one, Pi.div_apply] using
      (((hA.mul hL).div hK one_ne_zero).div_const (finrank K L : ℝ))
  have hMKpos : ∀ᶠ s : ℝ in 𝓝[>] 1,
      0 < primeDirichletSeries K MK s := by
    exact (primeDirichletSeries_maximal_tendsto_atTop K).eventually
      (eventually_gt_atTop (0 : ℝ))
  have hMLpos : ∀ᶠ s : ℝ in 𝓝[>] 1,
      0 < primeDirichletSeries L ML s := by
    exact (primeDirichletSeries_maximal_tendsto_atTop L).eventually
      (eventually_gt_atTop (0 : ℝ))
  have hlogpos : ∀ᶠ s : ℝ in 𝓝[>] 1,
      0 < -Real.log (s - 1) := by
    exact tendsto_neg_log_sub_one_nhdsGT_one_atTop.eventually
      (eventually_gt_atTop (0 : ℝ))
  letI : Module.Finite K L :=
    Module.Finite.of_restrictScalars_finite ℚ K L
  have hn : (finrank K L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  change Tendsto
    (fun s : ℝ => primeDirichletSeries K (fullPrimes K L) s /
      primeDirichletSeries K MK s)
    (𝓝[>] (1 : ℝ)) (𝓝 (1 / (finrank K L : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hMKpos, hMLpos, hlogpos]
    with s hs hMK hML hlog
  have hs' : 1 < s := hs
  have hMKne : primeDirichletSeries K MK s ≠ 0 := ne_of_gt hMK
  have hMLne : primeDirichletSeries L ML s ≠ 0 := ne_of_gt hML
  have hlogne : -Real.log (s - 1) ≠ 0 := ne_of_gt hlog
  change ((primeDirichletSeries L (aboveFull K L) s /
        primeDirichletSeries L ML s) *
      (primeDirichletSeries L ML s / (-Real.log (s - 1)))) /
      (primeDirichletSeries K MK s / (-Real.log (s - 1))) /
      (finrank K L : ℝ) =
    primeDirichletSeries K (fullPrimes K L) s /
      primeDirichletSeries K MK s
  rw [full_series K L hs']
  have hlog0 : Real.log (s - 1) ≠ 0 := neg_ne_zero.mp hlogne
  field_simp [hMKne, hMLne, hlog0, hn]

end NumberField
