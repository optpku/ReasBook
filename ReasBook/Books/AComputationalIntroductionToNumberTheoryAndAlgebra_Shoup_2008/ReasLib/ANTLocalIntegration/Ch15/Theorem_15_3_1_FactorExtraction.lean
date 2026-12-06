/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_3_5
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_8_Stages
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_7_Exponents
import Mathlib.Tactic.Ring

@[expose] public section

namespace Ch15.SEFGcdBridge

/-- Deterministic factor extraction for a nontrivial square root of unity.

If `γ² = 1` and `γ ≠ ±1`, then `gcd(rep(γ - 1), n)` is a nontrivial factor
of `n`.  The last divisibility field is the representative divisibility used
by `sefShiftedSplits`. -/
theorem sefShiftedSplits_of_unit_sq_eq_one {n : ℕ} (hn : 1 < n)
    (γ : (ZMod n)ˣ) (hsq : γ ^ 2 = 1)
    (hγ₁ : γ ≠ 1) (hγneg : γ ≠ -1) :
    sefShiftedSplits γ (sefShiftedFactor γ) := by
  letI : NeZero n := ⟨by omega⟩
  let a : ZMod n := (γ : ZMod n) - 1
  let g : ℕ := Nat.gcd a.val n
  change g ∣ n ∧ 1 < g ∧ g < n ∧ g ∣ a.val
  have hsq' : (γ : ZMod n) ^ 2 = 1 := by
    simpa using congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) hsq
  have ha : a * ((γ : ZMod n) + 1) = 0 := by
    dsimp [a]
    calc
      ((γ : ZMod n) - 1) * ((γ : ZMod n) + 1) =
          (γ : ZMod n) ^ 2 - 1 := by ring
      _ = 0 := by rw [hsq']; simp
  have hg_right : g ∣ n := by
    exact Nat.gcd_dvd_right a.val n
  have hg_left : g ∣ a.val := by
    exact Nat.gcd_dvd_left a.val n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.val (by omega)
  have hg_le : g ≤ n := Nat.le_of_dvd (by omega) hg_right
  have hg_ne : g ≠ n := by
    intro hgn
    have hdiv : g ∣ a.val := hg_left
    have hndvd : n ∣ a.val := by simpa only [hgn] using hdiv
    have haz : a.val = 0 := by
      by_contra hz
      have hpos : 0 < a.val := Nat.pos_of_ne_zero hz
      have hle : n ≤ a.val := Nat.le_of_dvd hpos hndvd
      have hlt : a.val < n := ZMod.val_lt a
      omega
    have ha0 : a = 0 := (ZMod.val_eq_zero a).mp haz
    have hval : (γ : ZMod n) = 1 := by
      apply sub_eq_zero.mp
      simpa only [a] using ha0
    apply hγ₁
    apply Units.ext
    simpa using hval
  have hg_lt : g < n := by omega
  have hg_ne_one : g ≠ 1 := by
    intro hg_one
    have hcop : Nat.Coprime a.val n := by
      change Nat.gcd a.val n = 1
      simpa only [g] using hg_one
    have haunit : IsUnit a := by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val n).2 hcop
    obtain ⟨u,hu⟩ := haunit
    rw [← hu] at ha
    have hcancel := congrArg (fun b : ZMod n ↦ (↑u⁻¹ : ZMod n) * b) ha
    have hsum : (γ : ZMod n) + 1 = 0 := by
      simpa [← mul_assoc] using hcancel
    have hval : (γ : ZMod n) = -1 := by
      calc
        (γ : ZMod n) = ((γ : ZMod n) + 1) - 1 := by ring
        _ = -1 := by rw [hsum]; simp
    apply hγneg
    apply Units.ext
    simpa using hval
  have hg_one_lt : 1 < g := by omega
  exact ⟨hg_right, hg_one_lt, hg_lt, hg_left⟩

/-- Relation-collection/Stage-2 interface: the shifted relations and the
binary dependence give `γ² = 1`; if the actual SEF failure test does not
fire, its computed gcd is a nontrivial factor.  No probability, smoothness,
or runtime hypothesis is added here. -/
theorem sefShifted_stageTwo_computed_factor_splits {n : ℕ} [NeZero n]
    (hn : 1 < n) (primes : List ℕ) (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ)
    (k : ℕ) (hk : k = primes.length)
    (αs : Fin (k + 2) → (ZMod n)ˣ)
    (e : Fin (k + 2) → Fin k → ℕ) (c : Fin (k + 2) → ZMod 2)
    (hπ : ∀ p ∈ primes, (π p : ZMod n) = (p : ZMod n))
    (hrel : ∀ i, sefShiftedBeta primes π δ
      (fun j ↦ ((e i (Fin.cast hk.symm j)) : ℤ)) 0 = αs i ^ 2 * δ)
    (hdep : ∑ i, c i • sefShiftedExponentImage k (e i) = 0)
    (hγ₁ : sefShiftedGamma (sefShiftedAlpha αs c)
      (sefShiftedHalfBeta primes π δ k hk c e) ≠ 1)
    (hγneg : sefShiftedGamma (sefShiftedAlpha αs c)
      (sefShiftedHalfBeta primes π δ k hk c e) ≠ -1) :
    let γ := sefShiftedGamma (sefShiftedAlpha αs c)
      (sefShiftedHalfBeta primes π δ k hk c e)
    sefShiftedSplits γ (sefShiftedFactor γ) := by
  let γ := sefShiftedGamma (sefShiftedAlpha αs c)
    (sefShiftedHalfBeta primes π δ k hk c e)
  have hsq : γ ^ 2 = 1 := by
    dsimp [γ]
    exact sef_stageTwo_gamma_sq_eq_one primes π δ k hk αs e c hπ hrel hdep
  exact sefShiftedSplits_of_unit_sq_eq_one hn γ hsq hγ₁ hγneg

end Ch15.SEFGcdBridge

end
