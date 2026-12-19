/-
Authors: Yankun Wang
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An elementary uniform coprime-pair count in an odd arithmetic progression.
Only finite counts and a telescoping rational majorant enter the estimate. -/

open Finset

namespace Paper.CoprimeProgression

def value (s i : ℕ) : ℕ := 1 + 2*s*i

def goodPairs (s K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p => Nat.Coprime (value s p.1) (value s p.2)

private theorem divisor_coprime_step {d s i : ℕ} (hi : d ∣ value s i) : Nat.Coprime d (2*s) := by
  have ha := (Nat.gcd_dvd_left d (2*s)).trans hi
  have hb := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d (2*s)) i
  have hc := Nat.dvd_sub ha hb
  exact Nat.dvd_one.mp (by simpa [value] using hc)

private theorem dvd_index_sub {d s i j : ℕ} (hi : d ∣ value s i) (hj : d ∣ value s j) :
    d ∣ i-j := by
  have h := Nat.dvd_sub hi hj
  simp only [value, Nat.add_sub_add_left, ← Nat.mul_sub] at h
  exact (divisor_coprime_step hi).dvd_of_dvd_mul_left h

private theorem large_dvd_impossible {d s K : ℕ} {i j : Fin K} (hij : i ≠ j)
    (hi : d ∣ value s i) (hj : d ∣ value s j) : d ≤ K := by
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (dvd_index_sub hj hi)).trans (by omega)
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (dvd_index_sub hi hj)).trans (by omega)

private def divisibleIndices (s K d : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun i => d ∣ value s i

private theorem card_divisible (s K d : ℕ) (hd : 0 < d) :
    (divisibleIndices s K d).card ≤ K/d+1 := by
  rw [← Finset.card_range (K/d+1)]
  apply Finset.card_le_card_of_injOn (fun i : Fin K => i.val / d)
  · intro i _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  · intro i hi j hj hq
    apply Fin.ext
    have hI := (Finset.mem_filter.mp hi).2
    have hJ := (Finset.mem_filter.mp hj).2
    have hmodI := Nat.mod_add_div i.val d
    have hmodJ := Nat.mod_add_div j.val d
    change i.val / d = j.val / d at hq
    rw [hq] at hmodI
    have hiM := Nat.mod_lt i.val hd
    have hjM := Nat.mod_lt j.val hd
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (dvd_index_sub hJ hI)
      omega
    · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (dvd_index_sub hI hJ)
      omega

private def badFor (s K j : ℕ) : Finset (Fin K × Fin K) :=
  ((divisibleIndices s K (2*j+3)).product (divisibleIndices s K (2*j+3))).filter
    fun p => p.1 ≠ p.2

private theorem card_badFor (s K j : ℕ) : ((badFor s K j).card : ℝ) ≤
    4*(K:ℝ)^2 * (1/(2*(j:ℝ)+3)^2) := by
  let d := 2*j+3
  have hd : 0 < d := by dsimp [d]; omega
  by_cases h : d ≤ K
  · have hc := card_divisible s K d hd
    have hc' : ((divisibleIndices s K d).card : ℝ) ≤ 2*(K:ℝ)/(d:ℝ) := by
      have hk : (d:ℝ) ≤ K := by exact_mod_cast h
      have hdR : (0:ℝ) < d := by exact_mod_cast hd
      have hone : 1 ≤ (K:ℝ)/(d:ℝ) := (le_div_iff₀ hdR).mpr (by simpa using hk)
      have hfloor : ((K/d : ℕ):ℝ) ≤ (K:ℝ)/(d:ℝ) := Nat.cast_div_le
      have hcast : ((divisibleIndices s K d).card : ℝ) ≤ ((K/d : ℕ):ℝ)+1 := by exact_mod_cast hc
      calc
        _ ≤ (K:ℝ)/(d:ℝ)+1 := hcast.trans (by linarith)
        _ ≤ _ := by rw [mul_div_assoc]; linarith
    have hp : (badFor s K j).card ≤ (divisibleIndices s K d).card ^ 2 := by
      unfold badFor
      change (#(((divisibleIndices s K d).product (divisibleIndices s K d)).filter _)) ≤ _
      have hproduct := Finset.card_product (divisibleIndices s K d) (divisibleIndices s K d)
      exact (Finset.card_filter_le _ _).trans_eq (by simpa only [Finset.product_eq_sprod, pow_two] using hproduct)
    calc
      _ ≤ ((divisibleIndices s K d).card : ℝ)^2 := by exact_mod_cast hp
      _ ≤ (2*(K:ℝ)/(d:ℝ))^2 := pow_le_pow_left₀ (by positivity) hc' 2
      _ = _ := by
        push_cast [d]
        rw [div_pow, mul_pow, div_eq_mul_inv, one_div]
        ring
  · have he : badFor s K j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hprod,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hprod
      exact h (large_dvd_impossible hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private theorem tail_odd_weight (N : ℕ) :
    ∑ j ∈ Finset.range N, (1:ℝ)/(2*(j:ℝ)+5)^2 ≤ 1/8 - 1/(4*((N:ℝ)+2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hh : (1:ℝ)/(2*(N:ℝ)+5)^2 ≤ 1/(4*((N:ℝ)+2)) - 1/(4*((N:ℝ)+3)) := by
      calc
        _ ≤ 1/(4*((N:ℝ)+2)*((N:ℝ)+3)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = _ := by
          field_simp [show (N:ℝ)+2 ≠ 0 by positivity, show (N:ℝ)+3 ≠ 0 by positivity]
          ring
    have he : ((N:ℝ)+1)+2 = (N:ℝ)+3 := by ring
    rw [he]
    linarith

private theorem odd_weight_sum_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (1:ℝ)/(2*(j:ℝ)+3)^2 ≤ 17/72 := by
  cases N with
  | zero => norm_num
  | succ N =>
    rw [Finset.sum_range_succ']
    have hterm (j : ℕ) : (1:ℝ)/(2*(↑(j+1):ℝ)+3)^2 = 1/(2*(j:ℝ)+5)^2 := by
      push_cast
      ring
    simp_rw [hterm]
    have h := tail_odd_weight N
    norm_num at *
    linarith [show (0:ℝ) ≤ ((N:ℝ)+2)⁻¹ * (1/4:ℝ) by positivity]

private theorem offDiagonal_bad {s K : ℕ} {p : Fin K × Fin K} (hne : p.1 ≠ p.2)
    (hc : ¬ Nat.Coprime (value s p.1) (value s p.2)) :
    ∃ j ∈ Finset.range K, p ∈ badFor s K j := by
  obtain ⟨d, hprime, hdvd⟩ := Nat.exists_prime_and_dvd hc
  have hi := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hj := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hdK := large_dvd_impossible hne hi hj
  have hodd : d%2=1 := by
    rcases hprime.eq_two_or_odd with rfl | h
    · have h2 : 2 ∣ 2*s*(p.1.val) := ⟨s*p.1.val, by ring⟩
      have hh : 2 ∣ 1 := by simpa [value] using Nat.dvd_sub hi h2
      omega
    · exact h
  have hge := hprime.two_le
  let j := (d-3)/2
  have hd : 2*j+3=d := by dsimp [j]; omega
  refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
  unfold badFor divisibleIndices
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.symm ▸ hi⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.symm ▸ hj⟩⟩, hne⟩

/-- At least a `1/36` fraction of ordered index pairs have coprime values.
The proof bounds off-diagonal exceptions by a finite union over odd divisors. -/
theorem goodPairs_card_ge (s K : ℕ) (hK : 36 ≤ K) :
    (K:ℝ)^2/36 ≤ ((goodPairs s K).card:ℝ) := by
  let diag := (Finset.univ : Finset (Fin K)).image fun i => (i,i)
  let bad := (Finset.range K).biUnion (badFor s K)
  have hsub : (Finset.univ : Finset (Fin K × Fin K)) ⊆ goodPairs s K ∪ (diag ∪ bad) := by
    intro p _
    by_cases hc : Nat.Coprime (value s p.1) (value s p.2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p,hc⟩)
    · apply Finset.mem_union_right
      by_cases h : p.1 = p.2
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl h⟩)
      · obtain ⟨j,hj,hp⟩ := offDiagonal_bad h hc
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hp⟩)
  have hdiag : diag.card ≤ K := by
    simpa [diag] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin K))) (f := fun i => (i,i)))
  have hbad : (bad.card:ℝ) ≤ (17/18:ℝ)*(K:ℝ)^2 := by
    have h := Finset.card_biUnion_le (s := Finset.range K) (t := badFor s K)
    calc
      _ ≤ ∑ j ∈ Finset.range K, ((badFor s K j).card : ℝ) := by exact_mod_cast h
      _ ≤ ∑ j ∈ Finset.range K, 4*(K:ℝ)^2*(1/(2*(j:ℝ)+3)^2) :=
        Finset.sum_le_sum (fun j _ => card_badFor s K j)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hu := mul_le_mul_of_nonneg_left (odd_weight_sum_le K) (show 0 ≤ 4*(K:ℝ)^2 by positivity)
        nlinarith
  have htotal : (K:ℝ)^2 ≤ ((goodPairs s K).card:ℝ) + (diag.card:ℝ) + (bad.card:ℝ) := by
    have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le diag bad) _))
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hu
    exact_mod_cast (show K^2 ≤ (goodPairs s K).card + diag.card + bad.card by simpa [pow_two, add_assoc] using hu)
  have hdiagR : (diag.card:ℝ) ≤ K := by exact_mod_cast hdiag
  have hKR : (36:ℝ) ≤ K := by exact_mod_cast hK
  nlinarith [mul_nonneg (show 0 ≤ (K:ℝ) by positivity) (sub_nonneg.mpr hKR)]

end Paper.CoprimeProgression
