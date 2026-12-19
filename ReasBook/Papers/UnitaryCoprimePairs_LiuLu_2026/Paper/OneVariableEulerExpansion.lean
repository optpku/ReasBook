/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.UnitaryMobius
import UnitaryCoprimePairs_LiuLu_2026.Paper.CountingEstimate
import UnitaryCoprimePairs_LiuLu_2026.Paper.UnitaryTriangle

/-! The exact finite sum at the start of Lemma 3.2. The count in the second
coordinate is written in the original sample scale, with divisor l*d and
coprimality parameter 1. -/
namespace Paper.OneVariableEuler

private theorem scaled_unitary_iff {b l d : ℕ} (hl : 0 < l) :
    (Nat.IsUnitaryDivisor b (l*d) ∧ Nat.Coprime d l) ↔
      (Nat.IsUnitaryDivisor b l ∧ Nat.IsUnitaryDivisor (b/l) d) := by
  constructor
  · rintro ⟨hprod, hcop⟩
    have hlprod : Nat.IsUnitaryDivisor (l*d) l := by
      refine ⟨hl, Nat.dvd_mul_right l d, ?_⟩
      simpa only [Nat.mul_div_cancel_left _ hl] using hcop.symm
    refine ⟨UnitaryGCDProperties.unitary_trans hlprod hprod, ?_⟩
    simpa only [Nat.mul_div_cancel_left _ hl] using
      UnitaryGCDProperties.unitary_quotient hprod hl (Nat.dvd_mul_right l d)
  · rintro ⟨hlb, hdb⟩
    exact ⟨UnitaryGCDProperties.unitary_lift_product hlb hdb,
      (hlb.2.2.coprime_dvd_right hdb.2.1).symm⟩

/-- The pointwise unitary Möbius expansion, with every divisor in the same
finite cutoff for all pairs of sample values. -/
theorem semi_indicator_eq_mobius_sum (a b l n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hbn : b ≤ n) :
    (if Nat.gcdSemi a b = l then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 (n/l),
        if l*d ∣ a ∧ Nat.IsUnitaryDivisor b (l*d) ∧ Nat.Coprime d l then Paper.muStar d else 0 := by
  classical
  have hquot := UnitaryGCDProperties.semiQuotientIff_proof a b l ha hb hl
  by_cases hla : l ∣ a
  · by_cases hlb : Nat.IsUnitaryDivisor b l
    · have hcriterion : Nat.gcdSemi a b = l ↔ Nat.gcdSemi (a/l) (b/l) = 1 :=
        ⟨fun h ↦ (hquot.mp h.symm).2.2, fun h ↦ (hquot.mpr ⟨hla, hlb, h⟩).symm⟩
      have hal : 0 < a/l := Nat.div_pos (Nat.le_of_dvd ha hla) hl
      have hbl : 0 < b/l := Nat.div_pos (Nat.le_of_dvd hb hlb.2.1) hl
      have hsubset : Nat.unitaryDivisors (b/l) ⊆ Finset.Icc 1 (n/l) := by
        intro d hd
        have hdu := (Nat.mem_unitaryDivisors (b/l) d).mp hd
        exact Finset.mem_Icc.mpr ⟨hdu.1,
          (Nat.le_of_dvd hbl hdu.2.1).trans (Nat.div_le_div_right hbn)⟩
      calc
        _ = (if Nat.gcdSemi (a/l) (b/l) = 1 then (1 : ℝ) else 0) := by simp only [hcriterion]
        _ = ∑ d ∈ Nat.unitaryDivisors (b/l), if d ∣ a/l then Paper.muStar d else 0 :=
          (Paper.UnitaryMobius.sum_semiUnitary_muStar (a/l) (b/l) hal hbl).symm
        _ = ∑ d ∈ Nat.unitaryDivisors (b/l),
            if l*d ∣ a ∧ Nat.IsUnitaryDivisor b (l*d) ∧ Nat.Coprime d l then Paper.muStar d else 0 := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdu := (Nat.mem_unitaryDivisors (b/l) d).mp hd
          have heq : (d ∣ a/l) ↔ l*d ∣ a ∧ Nat.IsUnitaryDivisor b (l*d) ∧ Nat.Coprime d l := by
            constructor
            · intro hda
              exact ⟨Nat.mul_dvd_of_dvd_div hla hda, (scaled_unitary_iff hl).mpr ⟨hlb, hdu⟩⟩
            · intro hda
              exact Nat.dvd_div_of_mul_dvd hda.1
          simp only [heq]
        _ = _ := by
          apply Finset.sum_subset hsubset
          intro d hd hnot
          apply if_neg
          intro hterm
          exact hnot ((Nat.mem_unitaryDivisors (b/l) d).mpr ((scaled_unitary_iff hl).mp hterm.2).2)
    · have hnot : ¬ Nat.gcdSemi a b = l := fun h ↦ hlb (hquot.mp h.symm).2.1
      rw [if_neg hnot]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      apply if_neg
      intro hterm
      exact hlb ((scaled_unitary_iff hl).mp hterm.2).1
  · have hnot : ¬ Nat.gcdSemi a b = l := fun h ↦ hla (hquot.mp h.symm).1
    rw [if_neg hnot]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    apply if_neg
    intro hterm
    exact hla ((Nat.dvd_mul_right l d).trans hterm.1)

/-- Source finite expectation formula after interchanging the divisor and
coordinate sums. -/
theorem semi_probability_eq_mobius_sum (l n : ℕ) (hl : 0 < l) :
    Paper.pairProbability .semi l n =
      (∑ d ∈ Finset.Icc 1 (n/l), if Nat.Coprime d l then
        Paper.muStar d * ((n/(l*d) : ℕ) : ℝ) * Paper.countA (n : ℝ) (l*d) 1 else 0) /
          (n : ℝ)^2 := by
  classical
  let sample := Finset.Icc 1 n
  let divisors := Finset.Icc 1 (n/l)
  let f (a b d : ℕ) : ℝ :=
    if l*d ∣ a ∧ Nat.IsUnitaryDivisor b (l*d) ∧ Nat.Coprime d l then Paper.muStar d else 0
  unfold Paper.pairProbability
  change (∑ a : Fin n, ∑ b : Fin n, if Nat.gcdSemi (a.val+1) (b.val+1) = l then (1 : ℝ) else 0) /
    (n : ℝ)^2 = _
  congr 1
  calc
    (∑ a : Fin n, ∑ b : Fin n, if Nat.gcdSemi (a.val+1) (b.val+1) = l then (1 : ℝ) else 0) =
        ∑ a ∈ sample, ∑ b ∈ sample, if Nat.gcdSemi a b = l then (1 : ℝ) else 0 := by
      calc
        _ = ∑ a : Fin n, ∑ b ∈ sample, if Nat.gcdSemi (a.val+1) b = l then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          exact Paper.UnitaryTriangle.sum_fin_shift_eq_Icc n
            (fun b ↦ if Nat.gcdSemi (a.val+1) b = l then (1 : ℝ) else 0)
        _ = _ := Paper.UnitaryTriangle.sum_fin_shift_eq_Icc n
          (fun a ↦ ∑ b ∈ sample, if Nat.gcdSemi a b = l then (1 : ℝ) else 0)
    _ = ∑ a ∈ sample, ∑ b ∈ sample, ∑ d ∈ divisors, f a b d := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact semi_indicator_eq_mobius_sum a b l n (Finset.mem_Icc.mp ha).1
        (Finset.mem_Icc.mp hb).1 hl (Finset.mem_Icc.mp hb).2
    _ = ∑ a ∈ sample, ∑ d ∈ divisors, ∑ b ∈ sample, f a b d := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ d ∈ divisors, ∑ a ∈ sample, ∑ b ∈ sample, f a b d := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hfirst : (∑ a ∈ sample, if l*d ∣ a then (1 : ℝ) else 0) = ((n/(l*d) : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]
        simp [sample, Paper.Counting.card_positive_multiples]
      have hsecond : (∑ b ∈ sample, if Nat.IsUnitaryDivisor b (l*d) then (1 : ℝ) else 0) =
          Paper.countA (n : ℝ) (l*d) 1 := by
        unfold Paper.countA
        rw [← Finset.sum_filter]
        simp [sample]
      let weight := if Nat.Coprime d l then Paper.muStar d else 0
      calc
        _ = (∑ a ∈ sample, weight * (if l*d ∣ a then (1 : ℝ) else 0)) *
            ∑ b ∈ sample, if Nat.IsUnitaryDivisor b (l*d) then (1 : ℝ) else 0 := by
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          by_cases hda : l*d ∣ a <;> by_cases hdb : Nat.IsUnitaryDivisor b (l*d) <;>
            by_cases hc : Nat.Coprime d l <;> simp [f, weight, hda, hdb, hc]
        _ = (weight * (∑ a ∈ sample, if l*d ∣ a then (1 : ℝ) else 0)) *
            ∑ b ∈ sample, if Nat.IsUnitaryDivisor b (l*d) then (1 : ℝ) else 0 := by
          congr 1
          rw [Finset.mul_sum]
        _ = _ := by
          rw [hfirst, hsecond]
          by_cases hc : Nat.Coprime d l <;> simp [weight, hc]

end Paper.OneVariableEuler
