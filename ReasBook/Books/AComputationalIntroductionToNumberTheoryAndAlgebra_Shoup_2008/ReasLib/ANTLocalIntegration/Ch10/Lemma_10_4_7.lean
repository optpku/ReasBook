/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_4_1
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch10.Lemma_10_4_3
/-! CRT signs give the exact gcd as a product over negative components.
Nonempty and proper sign-index sets give a proper divisor. The full trial
may have halted earlier; its output is not incorrectly forced to equal the
g−1 iteration's candidate. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch10.CRTSplitting
open ANTLocal.Primality ANTLocal.ExponentFactoring
private theorem factorProjection_cast_val {n r : ℕ} (F : OddFactorization n r)
    [NeZero n] (i : Fin r) (β : (ZMod n)ˣ) :
    (β.val.val : ZMod (F.p i ^ F.e i)) = (factorProjection F i β).val := by
  rw [factorProjection, Units.coe_map]
  change _ = ZMod.castHom (componentPow_dvd F i) _ β.val
  rw [← ZMod.natCast_zmod_val β.val, map_natCast]
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt β.val)]

theorem gcd_of_signs (n r : ℕ) (F : OddFactorization n r) (β : (ZMod n)ˣ)
    (hβ : ∀ i, factorProjection F i β=1 ∨ factorProjection F i β = -1) :
    Nat.gcd (β.val.val+1) n =
      ∏ i ∈ (Finset.univ.filter (fun i => factorProjection F i β = -1)), F.p i^F.e i := by
  classical
  let f : Fin r → ℕ := fun i ↦ F.p i ^ F.e i
  let S := Finset.univ.filter (fun i ↦ factorProjection F i β = -1)
  let T := Finset.univ.filter (fun i ↦ factorProjection F i β ≠ -1)
  let x := β.val.val + 1
  let P := ∏ i ∈ S, f i
  let Q := ∏ i ∈ T, f i
  have hn : n ≠ 0 := by
    rw [F.product_eq]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (F.prime i).ne_zero)
  letI : NeZero n := ⟨hn⟩
  have hpq : n = P * Q := F.product_eq.trans
    (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i ↦ factorProjection F i β = -1) f).symm
  have hcast (i : Fin r) : (x : ZMod (f i)) = (factorProjection F i β).val + 1 := by
    change ((β.val.val + 1 : ℕ) : ZMod (f i)) = _
    rw [Nat.cast_add, Nat.cast_one, factorProjection_cast_val F i β]
  have hP : P ∣ x := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hnij
      exact Nat.coprime_iff_isRelPrime.mp (pairwise_componentPow_coprime F hnij)
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      apply (ZMod.natCast_eq_zero_iff x (f i)).mp
      rw [hcast, h]
      simp
  have hQ : x.Coprime Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    have hs := (Finset.mem_filter.mp hi).2
    have hplus : factorProjection F i β = 1 := (hβ i).resolve_right hs
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply ((F.prime i).coprime_iff_not_dvd).mpr
    intro hd
    have hfd : F.p i ∣ f i := dvd_pow_self _ (F.exponent_pos i).ne'
    have htwo : (2 : ZMod (F.p i)) = 0 := by
      let proj : ZMod (f i) →+* ZMod (F.p i) := ZMod.castHom hfd _
      have h2 : (x : ZMod (f i)) = 2 := by rw [hcast, hplus]; simp [one_add_one_eq_two]
      simpa only [map_ofNat, map_natCast] using ((congrArg proj h2).symm.trans
        ((map_natCast proj x).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)))
    have h2div := (ZMod.natCast_eq_zero_iff 2 (F.p i)).mp htwo
    have h2le := Nat.le_of_dvd (by decide : (0 : ℕ) < 2) h2div
    have h2ge := (F.prime i).two_le
    obtain ⟨k, hk⟩ := F.odd i
    omega
  change Nat.gcd x n = P
  rw [hpq]
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hP (dvd_mul_right _ _))
  apply (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left x (P * Q)) hQ).dvd_of_dvd_mul_right
  exact Nat.gcd_dvd_right _ _

theorem sign_of_mem_zpowers_neg_one {m : ℕ} {a : (ZMod m)ˣ}
    (h : a ∈ Subgroup.zpowers (-1 : (ZMod m)ˣ)) : a = 1 ∨ a = -1 := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  let u : (ZMod m)ˣ := -1
  have hu : u ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    apply Units.ext
    simp [u, pow_two]
  have hreduce : u ^ z = u ^ (z % 2) := calc
    _ = u ^ (2 * (z / 2) + z % 2) := by congr 1; omega
    _ = _ := by rw [zpow_add, zpow_mul, hu, one_zpow, one_mul]
  change u ^ z = 1 ∨ u ^ z = u
  rw [hreduce]
  have hm : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hm with h | h <;> simp [h]

/-- If a later squaring stage supplies a proper gcd, this prefix returns a proper divisor. -/
private theorem squareLoop_success_of_stage (n i : ℕ) (fuel : ℕ) (hi : i < fuel)
    (b : ZMod n) (ht : ProperFactor n (Nat.gcd ((b ^ (2 ^ i)).val + 1) n)) :
    ∃ d, squareLoop n fuel b = some d ∧ ProperFactor n d := by
  classical
  induction i generalizing fuel b with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [pow_zero, pow_one] at ht
      refine ⟨_, ?_, ht⟩
      have htest : 1 < Nat.gcd (b.val + 1) n ∧ Nat.gcd (b.val + 1) n < n :=
        ⟨ht.1, ht.2.1⟩
      simp only [squareLoop, if_pos htest]
  | succ i ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases h : 1 < Nat.gcd (b.val + 1) n ∧ Nat.gcd (b.val + 1) n < n
      · exact ⟨_, by simp [squareLoop, h], h.1, h.2, Nat.gcd_dvd_right _ _⟩
      · rw [squareLoop, if_neg h]
        apply ih fuel (by omega) (b ^ 2)
        rw [← pow_mul, ← pow_succ']
        exact ht

theorem splitting_witness (n r f : ℕ) (F : OddFactorization n r) (hr : 2≤r)
    (hf : 0<f) (hlambda : reducedTotient n∣f) (α : (ZMod n)ˣ)
    (hα : α∉signedPowerPreimage n (mainExponent F f)) :
    let β := α^mainExponent F f
    let S := Finset.univ.filter (fun i => factorProjection F i β = -1)
    S.Nonempty ∧ S≠Finset.univ ∧
      ProperFactor n (Nat.gcd (β.val.val+1) n) ∧
      ∃ d, trial n f α.val.val=some d ∧ ProperFactor n d := by
  classical
  let β := α ^ mainExponent F f
  let S := Finset.univ.filter (fun i ↦ factorProjection F i β = -1)
  let T := Finset.univ.filter (fun i ↦ factorProjection F i β ≠ -1)
  change S.Nonempty ∧ S ≠ Finset.univ ∧ ProperFactor n (Nat.gcd (β.val.val + 1) n) ∧
    ∃ d, trial n f α.val.val = some d ∧ ProperFactor n d
  obtain ⟨_, htype, hpowers⟩ := ANTLocal.Ch10.CRTImages.image_classification n r f F hr hf hlambda
  have signs (i : Fin r) : factorProjection F i β = 1 ∨ factorProjection F i β = -1 := by
    have hm := ((hpowers (crt F β)).mp ⟨α, rfl⟩) i
    change factorProjection F i β ∈ componentImage F f i at hm
    have hb (i : Fin r) : componentH F i ≤ maximumH F := by
      unfold maximumH
      have sub (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
        induction l generalizing a with
        | nil => simp
        | cons x l ih =>
          obtain ⟨ha, hl⟩ := ih (max a x)
          refine ⟨(le_max_left _ _).trans ha, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact (le_max_right _ _).trans ha
          · exact hl _ hy
      exact (sub _ 0).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rcases eq_or_lt_of_le (hb i) with he | he
    · rw [(htype i).1 he] at hm
      exact sign_of_mem_zpowers_neg_one hm
    · rw [(htype i).2 he, Subgroup.mem_bot] at hm
      exact Or.inl hm
  have hnot : β ∉ Subgroup.zpowers (-1 : (ZMod n)ˣ) := hα
  have hS : S.Nonempty := by
    by_contra hs
    apply hnot
    have heq : β = 1 := by
      apply (crtEquiv F).injective
      rw [crtEquiv_apply, map_one]
      funext i
      change factorProjection F i β = 1
      exact (signs i).resolve_right (fun hi ↦ hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    rw [heq]
    exact Subgroup.one_mem _
  have hT : T.Nonempty := by
    by_contra hs
    apply hnot
    have heq : β = -1 := by
      apply (crtEquiv F).injective
      simp only [crtEquiv_apply]
      funext i
      have hi : factorProjection F i β = -1 := by
        by_contra hn
        exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
      change factorProjection F i β = factorProjection F i (-1)
      rw [hi]
      apply Units.ext
      simp [factorProjection, Units.coe_map]
    rw [heq]
    exact Subgroup.mem_zpowers _
  have hsne : S ≠ Finset.univ := by
    intro h
    obtain ⟨i, hi⟩ := hT
    have hin : i ∈ S := h.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hin).2
  have hn : n ≠ 0 := by
    rw [F.product_eq]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (F.prime i).ne_zero)
  letI : NeZero n := ⟨hn⟩
  have hg : ProperFactor n (Nat.gcd (β.val.val + 1) n) := by
    let c : Fin r → ℕ := fun i ↦ F.p i ^ F.e i
    let P := ∏ i ∈ S, c i
    let Q := ∏ i ∈ T, c i
    have hnprod : n = P * Q := F.product_eq.trans
      (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i ↦ factorProjection F i β = -1) c).symm
    have hall (i : Fin r) : 1 < c i := one_lt_pow₀ (F.prime i).one_lt (F.exponent_pos i).ne'
    have product_gt_one (s : Finset (Fin r)) (hn : s.Nonempty) :
        1 < ∏ i ∈ s, c i := by
      obtain ⟨i, hi⟩ := hn
      have hp : 0 < ∏ j ∈ s, c j := by
        apply Nat.pos_of_ne_zero
        exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ (zero_lt_one.trans (hall j)).ne')
      exact (hall i).trans_le (Nat.le_of_dvd hp (Finset.dvd_prod_of_mem c hi))
    have hp := product_gt_one S hS
    have hq := product_gt_one T hT
    unfold ProperFactor
    rw [gcd_of_signs n r F β signs]
    change 1 < P ∧ P < n ∧ P ∣ n
    rw [hnprod]
    change 1 < P at hp
    change 1 < Q at hq
    refine ⟨hp, ?_, dvd_mul_right _ _⟩
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hq (zero_lt_one.trans hp)
  refine ⟨hS, hsne, hg, ?_⟩
  have hmax := Ch10.exponentFactoring_maximumH_bounds n r f F hr hf hlambda
  have hstage : maximumH F - 1 < twoExp f := by omega
  have hbase : Nat.gcd α.val.val n = 1 := ZMod.val_coe_unit_coprime α
  unfold trial
  rw [if_neg (not_not_intro hbase), ZMod.natCast_zmod_val]
  apply squareLoop_success_of_stage n (maximumH F - 1) (twoExp f) hstage
  have hEq : (((α : ZMod n) ^ ExponentFactoring.oddPart f) ^ (2 ^ (maximumH F - 1))) =
      (β : ZMod n) := by
    rw [← pow_mul]
    rfl
  rw [hEq]
  exact hg
end ANTLocal.Ch10.CRTSplitting
