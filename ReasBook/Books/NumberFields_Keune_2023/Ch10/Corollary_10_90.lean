/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Remark_10_89_ResidueSystem
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Valued.ValuedField

/-! # Corollary 10.36 · Keune, *Number Fields* -/

@[expose] public section

open scoped Valued WithZero

namespace Valuation

theorem existsUnique_hasSum_uniformizer_zpow {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompleteSpace F] [(Valued.v : Valuation F ℤᵐ⁰).IsRankOneDiscrete]
    {S : Set 𝒪[F]} (hS : Ideal.IsResidueSystem 𝓂[F] S) {π : F}
    (hπ : (Valued.v : Valuation F ℤᵐ⁰).IsUniformizer π) (x : F) (hx : x ≠ 0) :
    ∃! data : ℤ × (ℕ → 𝒪[F]),
      (Valued.v : Valuation F ℤᵐ⁰) x = ((Valued.v : Valuation F ℤᵐ⁰) π) ^ data.1 ∧
      (∀ n, data.2 n ∈ S) ∧ data.2 0 ∉ 𝓂[F] ∧
      HasSum (fun n : ℕ ↦ (data.2 n : F) * π ^ (data.1 + (n : ℤ))) x := by
  classical
  let v : Valuation F ℤᵐ⁰ := Valued.v
  let q : ℤᵐ⁰ := v π
  have hp : π ≠ 0 := by
    exact hπ.ne_zero
  have hq : 0 < q := bot_lt_iff_ne_bot.mpr (by change v π ≠ 0; simpa using hp)
  have hq1 : q < 1 := by
    change v π < 1
    exact hπ.val_lt_one
  have hpower (a : F) (ha : a ≠ 0) : ∃ k : ℤ, v a = q ^ k := by
    have hva : v a ≠ 0 := (v.ne_zero_iff).mpr ha
    have hm : Units.mk0 (v a) hva ∈ MonoidWithZeroHom.valueGroup (.ofClass v) :=
      (MonoidWithZeroHom.ofClass v).mem_valueGroup (Set.mem_range_self a)
    rw [hπ.zpowers_eq_valueGroup] at hm
    obtain ⟨k, hk⟩ := hm
    refine ⟨k, ?_⟩
    simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0, q] using
      (congrArg (fun a : (ℤᵐ⁰)ˣ => a.val) hk).symm
  have hanti : StrictAnti (fun k : ℤ => q ^ k) :=
    zpow_right_strictAnti₀ hq hq1
  have hint (a : 𝒪[F]) : v (a : F) ≤ 1 := a.property
  have hu (a : 𝒪[F]) : IsUnit a ↔ v (a : F) = 1 := by
    constructor
    · rintro ⟨u, rfl⟩
      apply le_antisymm (hint _)
      have h : v ((↑u : 𝒪[F]) : F) * v ((↑u⁻¹ : 𝒪[F]) : F) = 1 := by
        rw [← map_mul]
        change v ((↑((↑u : 𝒪[F]) * (↑u⁻¹ : 𝒪[F])) : F)) = 1
        simp
      calc
        1 = v ((↑u : 𝒪[F]) : F) * v ((↑u⁻¹ : 𝒪[F]) : F) := h.symm
        _ ≤ v ((↑u : 𝒪[F]) : F) * 1 := mul_le_mul_right (hint _) _
        _ = _ := mul_one _
    · intro h
      have ha : (a : F) ≠ 0 := by
        intro e
        simp [e] at h
      let b : 𝒪[F] := ⟨(a : F)⁻¹, by change v ((a : F)⁻¹) ≤ 1; simp [h]⟩
      have hab : a * b = 1 := by
        apply Subtype.ext
        change (a : F) * (a : F)⁻¹ = 1
        exact mul_inv_cancel₀ ha
      exact ⟨⟨a, b, hab, by simpa only [mul_comm] using hab⟩, rfl⟩
  have hm (a : 𝒪[F]) : a ∈ 𝓂[F] ↔ v (a : F) < 1 := by
    change (¬ IsUnit a) ↔ _
    rw [hu]
    exact ⟨lt_of_le_of_ne (hint a), ne_of_lt⟩
  have hrep (a : 𝒪[F]) : ∃! b : 𝒪[F], b ∈ S ∧ a - b ∈ 𝓂[F] := by
    have hneg (b : 𝒪[F]) : b - a ∈ 𝓂[F] ↔ a - b ∈ 𝓂[F] := by
      constructor <;> intro h <;> simpa only [neg_sub] using (𝓂[F]).neg_mem h
    have heq (b : 𝒪[F]) : Ideal.Quotient.mk (𝓂[F]) b = Ideal.Quotient.mk (𝓂[F]) a ↔ a - b ∈ 𝓂[F] := by
      rw [Ideal.Quotient.eq, hneg]
    exact (existsUnique_congr (fun b => and_congr_right (fun _ => heq b))).mp
      (hS (Ideal.Quotient.mk (𝓂[F]) a))
  have hsame (a b : 𝒪[F]) (ha : a ∈ S) (hb : b ∈ S) (hab : a - b ∈ 𝓂[F]) : a = b :=
    (hrep a).unique ⟨ha, by simp⟩ ⟨hb, hab⟩
  have hadd (a b : F) : v (a + b) ≤ max (v a) (v b) := by
    exact v.map_add a b
  have hsub (a b : F) : v (a - b) ≤ max (v a) (v b) := by
    simpa only [sub_eq_add_neg, map_neg] using hadd a (-b)
  have hsumle (s : Finset ℕ) (g : ℕ → F) (c : ℤᵐ⁰) (h : ∀ i ∈ s, v (g i) ≤ c) :
      v (∑ i ∈ s, g i) ≤ c := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hadd _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))
  have hsmall (a : ℤᵐ⁰) (ha : 0 < a) : ∃ n : ℕ, q ^ n < a := by
    generalize hqeq : q = b at hq1 hq ⊢
    lift b to Multiplicative ℤ using hq.ne'
    lift a to Multiplicative ℤ using ha.ne'
    have hb : Multiplicative.toAdd b < 0 := by exact_mod_cast hq1
    let n := (1 - Multiplicative.toAdd a).toNat
    have hn : -(n : ℤ) < Multiplicative.toAdd a := by dsimp [n]; omega
    refine ⟨n, ?_⟩
    have hh := mul_le_mul_of_nonneg_left (show Multiplicative.toAdd b ≤ -1 by omega)
      (Int.natCast_nonneg n)
    rw [← WithZero.coe_pow, WithZero.coe_lt_coe]
    change (n : ℤ) * Multiplicative.toAdd b < Multiplicative.toAdd a
    exact hh.trans_lt (by simpa only [mul_neg, mul_one] using hn)
  have ht (g : Finset ℕ → F) :
      Filter.Tendsto g Filter.atTop (nhds 0) ↔
        ∀ k : ℤ, Filter.Eventually (fun s => v (g s) < q ^ k) Filter.atTop := by
    rw [(Valued.hasBasis_nhds_zero F ℤᵐ⁰).tendsto_right_iff]
    constructor
    · intro h k
      have hk : v.restrict (π ^ k) ≠ 0 := by
        exact ((v.restrict_pos_iff _).mpr ((v.ne_zero_iff.mpr (zpow_ne_zero _ hp)).bot_lt)).ne'
      filter_upwards [h (Units.mk0 (v.restrict (π ^ k)) hk) trivial] with s hs
      change v.restrict (g s) < v.restrict (π ^ k) at hs
      simpa only [map_zpow₀, q] using (v.restrict_lt_iff.mp hs)
    · intro h u _
      let t : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding u.val
      have ht : 0 < t := by
        change 0 < MonoidWithZeroHom.ValueGroup₀.embedding u.val
        rw [← map_zero (MonoidWithZeroHom.ValueGroup₀.embedding
          (f := (.ofClass (Valued.v : Valuation F ℤᵐ⁰))))]
        exact MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (Units.zero_lt u)
      obtain ⟨n, hn⟩ := hsmall t ht
      filter_upwards [h (n : ℤ)] with s hs
      exact v.restrict_lt_iff_lt_embedding.mpr
        (hs.trans (by simpa only [zpow_natCast] using hn))
  obtain ⟨N, hN⟩ := hpower x hx
  have hnorm : v (x / π ^ N) = 1 := by
    rw [map_div₀, map_zpow₀, hN]
    exact div_self (ne_of_gt (zpow_pos hq N))
  let a₀ : 𝒪[F] := ⟨x / π ^ N, hnorm.le⟩
  let d (a : 𝒪[F]) : 𝒪[F] := (hrep a).exists.choose
  have hd (a : 𝒪[F]) : d a ∈ S ∧ a - d a ∈ 𝓂[F] := (hrep a).exists.choose_spec
  have hgap (a : F) (ha : v a < 1) : v a ≤ q := by
    by_cases haz : a = 0
    · simpa [haz] using hq.le
    obtain ⟨k, hk⟩ := hpower a haz
    have hk0 : 0 < k := by
      by_contra! hh
      have hh' := hanti.antitone hh
      change q ^ (0 : ℤ) ≤ q ^ k at hh'
      rw [zpow_zero, ← hk] at hh'
      exact (not_le_of_gt ha) hh'
    rw [hk]
    have hh := hanti.antitone (show (1 : ℤ) ≤ k by omega)
    simpa only [zpow_one] using hh
  let step (a : 𝒪[F]) : 𝒪[F] := ⟨((a : F) - (d a : F)) / π, by
    change v (((a : F) - (d a : F)) / π) ≤ 1
    rw [map_div₀, div_le_iff₀ hq, one_mul]
    exact hgap _ ((hm _).mp (hd a).2)⟩
  let u : ℕ → 𝒪[F] := Nat.rec a₀ (fun _ a => step a)
  let r : ℕ → 𝒪[F] := fun n => d (u n)
  let f : ℕ → F := fun n => (r n : F) * π ^ (N + (n : ℤ))
  have hrec (n : ℕ) : (u n).1 = (r n : F) + (u (n + 1)).1 * π := by
    change (u n).1 = (r n : F) + (((u n).1 - (r n : F)) / π) * π
    rw [div_mul_cancel₀ _ hp]
    ring
  have htel (n : ℕ) : x = (∑ i ∈ Finset.range n, f i) + (u n).1 * π ^ (N + (n : ℤ)) := by
    induction n with
    | zero => simpa [u, a₀] using (div_mul_cancel₀ x (zpow_ne_zero N hp)).symm
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hrec n]
      change _ = _ + (r n : F) * π ^ (N + (n : ℤ)) + (u (n + 1)).1 * π ^ (N + ((n + 1 : ℕ) : ℤ))
      simp only [show N + ((n + 1 : ℕ) : ℤ) = (N + (n : ℤ)) + 1 by omega, zpow_add₀ hp, zpow_one]
      ring
  have hmul (a : F) (j : ℤ) : v (a * π ^ j) = v a * q ^ j := by
    simp only [q, map_mul, map_zpow₀]
  have hbnd (a : 𝒪[F]) (j : ℤ) : v ((a : F) * π ^ j) ≤ q ^ j := by
    rw [hmul]
    simpa only [one_mul] using mul_le_mul_left (hint a) (q ^ j)
  have hrSum : HasSum f x := by
    have hh : Filter.Tendsto (fun s : Finset ℕ => (∑ i ∈ s, f i) - x) Filter.atTop (nhds 0) := by
      apply (ht _).mpr
      intro k
      let m : ℕ := (k - N + 1).toNat
      have hm' : k < N + (m : ℤ) := by dsimp [m]; omega
      filter_upwards [Filter.eventually_ge_atTop (Finset.range m)] with s hs
      have hs' : Finset.range m ⊆ s := hs
      have hsplit : (∑ i ∈ s \ Finset.range m, f i) + (∑ i ∈ Finset.range m, f i) = ∑ i ∈ s, f i := Finset.sum_sdiff hs'
      have he : (∑ i ∈ s, f i) - x = (∑ i ∈ s \ Finset.range m, f i) - (u m).1 * π ^ (N + (m : ℤ)) := by
        rw [← hsplit, htel m]
        ring
      rw [he]
      apply lt_of_le_of_lt ((hsub _ _).trans (max_le ?_ (hbnd (u m) _))) (hanti hm')
      apply hsumle
      intro i hi
      have hi' : m ≤ i := by
        have hn := (Finset.mem_sdiff.mp hi).2
        simp only [Finset.mem_range, not_lt] at hn
        exact hn
      exact (hbnd (r i) _).trans (hanti.antitone (by omega))
    change Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) Filter.atTop (nhds x)
    simpa only [sub_add_cancel, zero_add] using hh.add (tendsto_const_nhds (x := x))
  have hr0 : r 0 ∉ 𝓂[F] := by
    intro hr
    have hh := (𝓂[F]).add_mem (hd a₀).2 hr
    have ha : a₀ ∈ 𝓂[F] := by simpa [r, u] using hh
    have hh' := (hm a₀).mp ha
    change v (x / π ^ N) < 1 at hh'
    rw [hnorm] at hh'
    exact (lt_irrefl _) hh'
  refine ⟨(N, r), ⟨hN, fun n => (hd (u n)).1, hr0, hrSum⟩, ?_⟩
  rintro ⟨M, t⟩ ⟨hM, htS, _, htSum⟩
  change v x = q ^ M at hM
  have hMN : M = N := hanti.injective (hM.symm.trans hN)
  subst M
  congr 1
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hne
    have hvd : v ((t n : F) - (r n : F)) = 1 := by
      apply le_antisymm ((hsub _ _).trans (max_le (hint _) (hint _)))
      apply le_of_not_gt
      intro hh
      exact hne (hsame _ _ (htS n) (hd (u n)).1 ((hm _).mpr hh))
    let g : ℕ → F := fun i => (t i : F) * π ^ (N + (i : ℤ)) - f i
    have hg : HasSum g 0 := by
      change Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, g i) Filter.atTop (nhds 0)
      change Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s,
        (t i : F) * π ^ (N + (i : ℤ))) Filter.atTop (nhds x) at htSum
      have htR : Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) Filter.atTop (nhds x) := hrSum
      simpa only [g, Finset.sum_sub_distrib, sub_self] using htSum.sub htR
    have hg' : Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, g i) Filter.atTop (nhds 0) := hg
    have hev := (ht _).mp hg' (N + (n : ℤ))
    have hbad : Filter.Eventually (fun _ : Finset ℕ => False) Filter.atTop := by
      filter_upwards [hev, Filter.eventually_ge_atTop ({n} : Finset ℕ)] with s hs hn
      have hn' : n ∈ s := hn (Finset.mem_singleton_self n)
      have hgn : v (g n) = q ^ (N + (n : ℤ)) := by
        change v ((t n : F) * π ^ (N + (n : ℤ)) - (r n : F) * π ^ (N + (n : ℤ))) = _
        rw [← sub_mul, hmul, hvd, one_mul]
      have htail : v (∑ i ∈ s.erase n, g i) ≤ q ^ (N + ((n + 1 : ℕ) : ℤ)) := by
        apply hsumle
        intro i hi
        by_cases hin : i < n
        · simp [g, f, ih i hin]
        · have hi' : n + 1 ≤ i := by
            have hni := (Finset.mem_erase.mp hi).1
            omega
          exact (hsub _ _).trans (max_le ((hbnd (t i) _).trans (hanti.antitone (by omega)))
            ((hbnd (r i) _).trans (hanti.antitone (by omega))))
      have he : g n = (∑ i ∈ s, g i) - (∑ i ∈ s.erase n, g i) := by
        have h := Finset.sum_erase_add _ (fun i => g i) hn'
        rw [← h]
        ring
      have hh := hsub (∑ i ∈ s, g i) (∑ i ∈ s.erase n, g i)
      rw [← he, hgn] at hh
      exact (not_lt_of_ge hh) (max_lt hs (htail.trans_lt (hanti (by omega))))
    exact (Filter.eventually_false_iff_eq_bot.mp hbad |> fun h => (Filter.neBot_iff.mp (inferInstance : Filter.NeBot (Filter.atTop : Filter (Finset ℕ)))) h)

end Valuation
