/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceLowerBoundGrid
import UnitaryCoprimePairs_LiuLu_2026.Paper.PairGCDScaling

/-! Separated rows for each target l ≥ 2. -/
namespace Paper
namespace VarianceLowerBound

private theorem progression_coprime_step (l i : ℕ) :
    Nat.Coprime l (CoprimeProgression.value l i) := by
  have he : CoprimeProgression.value l i = 1+l*(2*i) := by
    unfold CoprimeProgression.value
    ring
  simp [he]

private theorem directedKernel_nonneg (kind : PairKind) (l : ℕ) {n : ℕ} (a b : Fin n) :
    0 ≤ directedKernel kind l a b := by
  unfold directedKernel
  split_ifs <;> norm_num

/-- A uniform positive variance bound for both paper models when l ≥ 2.
The same proof applies to the ordinary gcd model. -/
theorem cubic_variance_target_ge_two (kind : PairKind) (l m n : ℕ) (hl : 2 ≤ l)
    (hm : 2 ≤ m) (hn : 144*l^2 ≤ n) :
    (1/(8*(1152*(l:ℝ)^4)^2))*(m:ℝ)^3 ≤ variance kind l m n := by
  let K := n/(4*l^2)
  have hl0 : 0 < l := by omega
  have hM : 0 < 4*l^2 := by positivity
  have ⟨h36, hKM, hnK⟩ := progression_width hl0 hn
  change 36 ≤ K at h36
  change K*(4*l^2) ≤ n at hKM
  change n ≤ K*(8*l^2) at hnK
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < K) hM) hKM
  let v : Fin K → ℕ := fun i ↦ l*CoprimeProgression.value l i
  have hvlo (i : Fin K) : 2 ≤ v i := hl.trans (Nat.le_mul_of_pos_right _ (by
    unfold CoprimeProgression.value
    omega))
  have hvhi (i : Fin K) : v i ≤ n := by
    calc
      v i ≤ l*(2*l*K) := Nat.mul_le_mul_left l (progression_value_le hl0 i)
      _ = (2*l^2)*K := by ring
      _ ≤ (4*l^2)*K := Nat.mul_le_mul_right K (by omega)
      _ = K*(4*l^2) := Nat.mul_comm _ _
      _ ≤ _ := hKM
  have hvi : Function.Injective v := by
    intro i j h
    apply progression_value_injective hl0
    exact Nat.eq_of_mul_eq_mul_left hl0 h
  have hvsub : Function.Injective (fun i ↦ v i-1) := by
    intro i j h
    apply hvi
    change v i-1 = v j-1 at h
    have := hvlo i
    have := hvlo j
    omega
  let a := positiveEmbedding v (fun i ↦ by have := hvlo i; omega) hvhi hvi
  let b := positiveEmbedding (fun i ↦ v i-1) (fun i ↦ by
    show 0 < v i-1
    have := hvlo i
    omega)
    (fun i ↦ (Nat.sub_le _ _).trans (hvhi i)) hvsub
  have ha (i : Fin K) : (a i).val+1 = v i := positiveEmbedding_value _ _ _ _ _
  have hb (i : Fin K) : (b i).val+1 = v i-1 := positiveEmbedding_value _ _ _ _ _
  have hdiv (i : Fin K) : l ∣ v i := dvd_mul_right _ _
  have hbdiv (i : Fin K) : ¬ l ∣ v i-1 := by
    intro h
    have hh := Nat.dvd_sub (hdiv i) h
    have he : v i-(v i-1)=1 := by have := hvlo i; omega
    rw [he, Nat.dvd_one] at hh
    omega
  have hab (i j : Fin K) : a i ≠ b j := by
    intro h
    apply hbdiv j
    rw [← hb j, ← h, ha i]
    exact hdiv i
  have hz (i : Fin K) (z : Fin n) :
      directedKernel kind l (b i) z = 0 ∧ directedKernel kind l z (b i) = 0 := by
    constructor
    · unfold directedKernel
      apply if_neg
      intro h
      apply hbdiv i
      rw [← hb i, ← h]
      exact pairGCD_dvd_left kind _ _
    · unfold directedKernel
      apply if_neg
      intro h
      apply hbdiv i
      rw [← hb i, ← h]
      exact pairGCD_dvd_right kind _ _
  have h0 (i : Fin K) (z : Fin n) : 0 ≤ rowContribution kind l (a i) (b i) z := by
    simpa only [rowContribution, (hz i z).1, (hz i z).2, add_zero, sub_zero] using
      add_nonneg (directedKernel_nonneg kind l (a i) z) (directedKernel_nonneg kind l z (a i))
  have hgood (p : Fin K × Fin K) (hp : p ∈ CoprimeProgression.goodPairs l K) :
      2 ≤ rowContribution kind l (a p.1) (b p.1) (a p.2) := by
    have hc : Nat.Coprime (CoprimeProgression.value l p.1) (CoprimeProgression.value l p.2) :=
      (Finset.mem_filter.mp hp).2
    have h12 : pairGCD kind (v p.1) (v p.2) = l :=
      pairGCD_scaled_coprime kind hl0 hc (progression_coprime_step l _) (progression_coprime_step l _)
    have h21 : pairGCD kind (v p.2) (v p.1) = l :=
      pairGCD_scaled_coprime kind hl0 hc.symm (progression_coprime_step l _) (progression_coprime_step l _)
    have h1 : directedKernel kind l (a p.1) (a p.2) = 1 := by simp [directedKernel, ha, h12]
    have h2 : directedKernel kind l (a p.2) (a p.1) = 1 := by simp [directedKernel, ha, h21]
    rw [rowContribution, h1, h2, (hz p.1 (a p.2)).1, (hz p.1 (a p.2)).2] <;> norm_num
  exact cubic_variance_from_progression_rows kind l m n K hl0 hm hn0 h36 hnK a b a hab h0 hgood

end VarianceLowerBound
end Paper
