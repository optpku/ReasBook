/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceLowerBoundGrid
import UnitaryCoprimePairs_LiuLu_2026.Paper.PairGCDScaling

/-! The odd-row and doubled-row construction for the level l=1. A coprime
odd pair gives a contribution of two in the corresponding doubled column. -/
namespace Paper
namespace VarianceLowerBound

private theorem one_indicator_le_of_le {u v : ℕ} (hu : 0 < u) (h : u ≤ v) :
    (if v = 1 then (1:ℝ) else 0) ≤ (if u = 1 then 1 else 0) := by
  by_cases hv : v = 1
  · have hu1 : u = 1 := by omega
    simp [hv,hu1]
  · by_cases hu1 : u = 1 <;> simp [hv,hu1]

/-- A uniform cubic variance lower bound at level one for all three gcd kernels. -/
theorem cubic_variance_one (kind : PairKind) (m n : ℕ) (hm : 2 ≤ m) (hn : 144 ≤ n) :
    (1/(8*(1152:ℝ)^2))*(m:ℝ)^3 ≤ variance kind 1 m n := by
  let K := n/4
  have hw : 36 ≤ K ∧ K*4 ≤ n ∧ n ≤ K*8 := by
    simpa only [K, one_pow, mul_one] using
      (progression_width (l := 1) (n := n) (by decide) (by simpa using hn))
  obtain ⟨hK,hfit,hcover⟩ := hw
  let A : Fin K → ℕ := fun i => CoprimeProgression.value 1 i
  let B : Fin K → ℕ := fun i => 2*A i
  have hApos (i : Fin K) : 0 < A i := by
    dsimp [A,CoprimeProgression.value]
    omega
  have hBpos (i : Fin K) : 0 < B i := Nat.mul_pos (by decide) (hApos i)
  have hAmax (i : Fin K) : A i ≤ 2*K := by
    simpa only [A, mul_one] using (progression_value_le (l := 1) (by decide) i)
  have hAfit (i : Fin K) : A i ≤ n := by have := hAmax i; omega
  have hBfit (i : Fin K) : B i ≤ n := by
    have := hAmax i
    dsimp [B]
    omega
  have hAinj : Function.Injective A := progression_value_injective (l := 1) (by decide)
  have hBinj : Function.Injective B := by
    intro i j hij
    apply hAinj
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)) hij
  let a := positiveEmbedding A hApos hAfit hAinj
  let b := positiveEmbedding B hBpos hBfit hBinj
  have hav (i : Fin K) : (a i).val+1 = A i :=
    positiveEmbedding_value A hApos hAfit hAinj i
  have hbv (i : Fin K) : (b i).val+1 = B i :=
    positiveEmbedding_value B hBpos hBfit hBinj i
  have hA2 (i : Fin K) : Nat.Coprime (A i) 2 := by
    apply Nat.coprime_two_right.mpr
    refine ⟨i.val,?_⟩
    dsimp [A,CoprimeProgression.value]
    omega
  have hab (i j : Fin K) : a i ≠ b j := by
    intro hij
    have he := congrArg (fun z : Fin n => z.val+1) hij
    change (a i).val+1 = (b j).val+1 at he
    rw [hav, hbv] at he
    dsimp [B,A,CoprimeProgression.value] at he
    omega
  have h0 (i : Fin K) (z : Fin n) : 0 ≤ rowContribution kind 1 (a i) (b i) z := by
    have hz : 0 < z.val+1 := Nat.succ_pos _
    have hleft : pairGCD kind (A i) (z.val+1) ≤ pairGCD kind (B i) (z.val+1) := by
      simpa only [B, Nat.mul_comm (A i) 2] using
        pairGCD_le_mul_left kind (hApos i) hz (hA2 i)
    have hright : pairGCD kind (z.val+1) (A i) ≤ pairGCD kind (z.val+1) (B i) := by
      simpa only [B, Nat.mul_comm (A i) 2] using
        pairGCD_le_mul_right kind hz (hApos i) (hA2 i)
    simp only [rowContribution, directedKernel, hav, hbv]
    exact sub_nonneg.mpr (add_le_add
      (one_indicator_le_of_le (pairGCD_pos kind (hApos i)) hleft)
      (one_indicator_le_of_le (pairGCD_pos kind hz) hright))
  have hgood (p : Fin K × Fin K) (hp : p ∈ CoprimeProgression.goodPairs 1 K) :
      2 ≤ rowContribution kind 1 (a p.1) (b p.1) (b p.2) := by
    have hc : Nat.Coprime (A p.1) (A p.2) := by
      simpa [CoprimeProgression.goodPairs,A] using hp
    have hc' : Nat.Coprime (A p.1) (B p.2) :=
      Nat.coprime_mul_iff_right.mpr ⟨hA2 p.1,hc⟩
    have h11 := pairGCD_eq_one_of_coprime kind hc'
    have h12 := pairGCD_eq_one_of_coprime kind hc'.symm
    have h21 : pairGCD kind (B p.1) (B p.2) = 2 :=
      pairGCD_scaled_coprime kind (by decide) hc (hA2 p.1).symm (hA2 p.2).symm
    have h22 : pairGCD kind (B p.2) (B p.1) = 2 :=
      pairGCD_scaled_coprime kind (by decide) hc.symm (hA2 p.2).symm (hA2 p.1).symm
    norm_num [rowContribution, directedKernel, hav, hbv, h11, h12, h21, h22]
  simpa only [Nat.cast_one, one_pow, mul_one] using
    cubic_variance_from_progression_rows kind 1 m n K (by decide) hm (by omega) hK
      (by simpa using hcover) a b b hab h0 hgood

end VarianceLowerBound
end Paper
