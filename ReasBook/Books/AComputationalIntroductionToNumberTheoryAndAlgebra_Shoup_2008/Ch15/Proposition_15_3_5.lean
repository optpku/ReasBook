/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Lemma_15_3_2
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_7_Exponents
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_8_Stages
import Mathlib.Tactic.Ring

public section

namespace Ch15

/-- The next analysis question is the exact failure probability. -/
alias sef_stage_two_failure := AntStatements.Ch15.sef_exact_failure_probability


/-! The printed paragraph carrying this label is a transition into Lemma 15.5 and states no
proposition. The labeled entry below therefore attaches the source's Stage-2 identity from the
same section of §15.3 (after (15.7)): for `α := ∏ᵢ αᵢ^{cᵢ}` and
`β := π₁^{e₁/2} ⋯ πₖ^{eₖ/2} δ^{-e_{k+1}/2}`, the quotient `γ := α / β` satisfies `γ² = 1`
in `Zₙ*`. -/

/-- Proposition 15.3.5: the Stage-2 quotient `γ = Ch15.sefShiftedGamma α β` of Algorithm SEF
is a square root of `1`, `γ² = 1` in `Zₙ*`, for the concrete shifted relations (15.7). The source
objects are reused directly: the units `αᵢ ∈ Zₙ*` (with `[NeZero n]` standing for `n ≠ 0`),
`δ ∈ Zₙ*`, the residue classes `πⱼ` of the primes `pⱼ`, and the binary dependence coefficients
`c` supplied by Gaussian elimination. -/
theorem sef_stageTwo_gamma_sq_eq_one {n : ℕ} [NeZero n] (primes : List ℕ)
    (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ) (k : ℕ) (hk : k = primes.length)
    (αs : Fin (k + 2) → (ZMod n)ˣ)
    (e : Fin (k + 2) → Fin k → ℕ) (c : Fin (k + 2) → ZMod 2)
    (hπ : ∀ p ∈ primes, (π p : ZMod n) = (p : ZMod n))
    (hrel : ∀ i, sefShiftedBeta primes π δ
      (fun j ↦ ((e i (Fin.cast hk.symm j)) : ℤ)) 0 = αs i ^ 2 * δ)
    (hdep : ∑ i, c i • sefShiftedExponentImage k (e i) = 0) :
    sefShiftedGamma (sefShiftedAlpha αs c) (sefShiftedHalfBeta primes π δ k hk c e) ^ 2 = 1 := by
  subst k
  let k := primes.length
  let C (i : Fin (k+2)) : ℕ := (c i).val
  let D (j : Fin k) : ℤ := ∑ i, (C i : ℤ) * (e i j : ℤ)
  let m : ℤ := ∑ i, (C i : ℤ)
  let A := sefShiftedAlpha αs c
  let B := sefShiftedHalfBeta primes π δ k rfl c e
  let w (j : Fin k) := π (primes.get j)
  have evenCoord (j : Fin (k+1)) : 2 ∣ sefShiftedDualExponent k c e j := by
    have h := congrFun hdep j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      sefShiftedExponentImage] at h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [sefShiftedDualExponent, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val] using h
  have pre (j : Fin k) : sefShiftedDualExponent k c e (Fin.castSucc j) = D j := by
    unfold sefShiftedDualExponent D C
    apply Finset.sum_congr rfl
    intro i _
    simp [sefShiftedExponentVector, j.isLt]
  have final : sefShiftedDualExponent k c e (Fin.last k) = m := by
    unfold sefShiftedDualExponent m C
    simp [sefShiftedExponentVector]
  have evenD (j : Fin k) : 2 ∣ D j := pre j ▸ evenCoord (Fin.castSucc j)
  have evenM : 2 ∣ m := final ▸ evenCoord (Fin.last k)
  have row (i : Fin (k+2)) : (∏ j, w j ^ (e i j : ℤ)) = αs i ^ 2 * δ := by
    simpa only [sefShiftedBeta, Fin.cast_eq_self, zpow_zero, mul_one, w] using hrel i
  have powerRow (i : Fin (k+2)) :
      (αs i ^ 2 * δ) ^ C i = ∏ j, w j ^ ((C i : ℤ) * (e i j : ℤ)) := by
    rw [← row, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have combine {I : Type} [Fintype I] (x : (ZMod n)ˣ) (a : I → ℤ) :
      (∏ i, x ^ a i) = x ^ ∑ i, a i := by
    classical
    have go (s : Finset I) : (∏ i ∈ s, x ^ a i) = x ^ ∑ i ∈ s, a i := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
    exact go Finset.univ
  have Aprod : A ^ 2 * δ ^ m = ∏ j, w j ^ D j := calc
    _ = (∏ i, (αs i ^ C i) ^ 2) * ∏ i, δ ^ (C i : ℤ) := by
      rw [combine, Finset.prod_pow]
      rfl
    _ = ∏ i, (αs i ^ 2 * δ) ^ C i := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (C i), zpow_natCast]
    _ = _ := by
      simp_rw [powerRow]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro j _
      exact combine _ _
  have hB : B = (∏ j, w j ^ (D j / 2)) * δ ^ (-m / 2) := by
    simp only [B, sefShiftedHalfBeta, sefShiftedHalfExponent, sefShiftedBeta,
      Fin.cast_eq_self, w, pre, final] <;> rfl
  have hs (j : Fin k) : (w j ^ (D j / 2)) ^ 2 = w j ^ D j := by
    rw [← zpow_natCast, ← zpow_mul]
    change w j ^ (D j / 2 * (2 : ℤ)) = _
    rw [Int.ediv_mul_cancel (evenD j)]
  have ht : (δ ^ (-m / 2)) ^ 2 * δ ^ m = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    change δ ^ (-m / 2 * (2 : ℤ) + m) = _
    rw [Int.ediv_mul_cancel (dvd_neg.mpr evenM), neg_add_cancel, zpow_zero]
  have Bprod : B ^ 2 * δ ^ m = ∏ j, w j ^ D j := by
    rw [hB, mul_pow, ← Finset.prod_pow, mul_assoc, ht, mul_one]
    exact Finset.prod_congr rfl (fun j _ ↦ hs j)
  have hab : A ^ 2 = B ^ 2 := mul_right_cancel (Aprod.trans Bprod.symm)
  change (A / B) ^ 2 = 1
  rw [div_pow, hab, div_self']

end Ch15

end
