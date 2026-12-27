/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Theorem_8_70
public import NumberFields_Keune_2023.Ch8.Proposition_8_80
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import NumberFields_Keune_2023.Ch18.Proposition_18_111_Character
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K]

def artinL (φ : HeightOneSpectrum (𝓞 K) → Gal(L/K)) (χ : ExtensionCharacter K L) (s : ℂ) : ℂ :=
  ∏' 𝔭 : {P : HeightOneSpectrum (𝓞 K) // χ.toIdeal P.toNonZeroIdeal ≠ 0},
    (1 - (χ.toGalois (φ 𝔭.1) : ℂ) / (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ s)⁻¹

/-- The Artin L-function `𝓛(s, χ, L : K)` is the Euler product of its local factors: for a chosen
Frobenius family `φ` and a character `χ`, it is
`∏' 𝔭, (1 - χ(φ_𝔭) / N(𝔭)^s)⁻¹`, the product running over the primes `𝔭` of `K` with
`χ(𝔭) ≠ 0`. -/
theorem artinL_def (φ : HeightOneSpectrum (𝓞 K) → Gal(L/K)) (χ : ExtensionCharacter K L) (s : ℂ) :
    artinL φ χ s = ∏' 𝔭 : {P : HeightOneSpectrum (𝓞 K) // χ.toIdeal P.toNonZeroIdeal ≠ 0},
      (1 - (χ.toGalois (φ 𝔭.1) : ℂ) / (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ s)⁻¹ := rfl

def dirichletLSeries (χ : (Ideal (𝓞 K))⁰ → ℂ) (s : ℂ) : ℂ :=
  ∑' 𝔞 : (Ideal (𝓞 K))⁰, χ 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s

/-- The Dirichlet L-series `L(s, χ)` is the Dirichlet series `∑' 𝔞, χ(𝔞) / N(𝔞)^s`, summed over
the nonzero integral ideals `𝔞` of `K`. -/
theorem dirichletLSeries_def (χ : (Ideal (𝓞 K))⁰ → ℂ) (s : ℂ) :
    dirichletLSeries χ s =
      ∑' 𝔞 : (Ideal (𝓞 K))⁰, χ 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s := rfl

theorem dirichletLSeries_one (s : ℂ) (hs : 1 < s.re) :
    dirichletLSeries (fun (_ : (Ideal (𝓞 K))⁰) ↦ 1) s = dedekindZeta K s := by
  classical
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  let f (I : Ideal (𝓞 K)) : ℂ := 1 / (Ideal.absNorm I : ℂ) ^ s
  have hz : f 0 = 0 := by simp [f, hs0]
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_inverse_absNorm_rpow K hs).congr
    intro a
    by_cases ha : Ideal.absNorm a = 0
    · have ha' : a = 0 := Ideal.absNorm_eq_zero_iff.mp ha
      rw [ha', hz, norm_zero, map_zero, Nat.cast_zero, Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · dsimp [f]
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero ha),
        Real.rpow_neg (Nat.cast_nonneg _), one_div]
  change (∑' a : {I : Ideal (𝓞 K) // I ∈ (↑((Ideal (𝓞 K))⁰) : Set (Ideal (𝓞 K)))}, f a.1) = _
  rw [tsum_subtype]
  have hfun : Set.indicator (↑((Ideal (𝓞 K))⁰) : Set (Ideal (𝓞 K))) f = f := by
    funext a
    by_cases ha : a = 0
    · subst a
      simpa using hz.symm
    · simp [mem_nonZeroDivisors_iff_ne_zero.mpr ha]
  rw [hfun]
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  let F (z : Σ n, {a : Ideal (𝓞 K) // Ideal.absNorm a = n}) := f (e z)
  have hF : Summable F := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, hF.tsum_sigma' (fun n ↦ by
    letI : Finite {a : Ideal (𝓞 K) // Ideal.absNorm a = n} := Ideal.finite_setOf_absNorm_eq n
    exact Summable.of_finite)]
  unfold dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  letI : Finite {a : Ideal (𝓞 K) // Ideal.absNorm a = n} := Ideal.finite_setOf_absNorm_eq n
  letI := Fintype.ofFinite {a : Ideal (𝓞 K) // Ideal.absNorm a = n}
  have he (a : {a : Ideal (𝓞 K) // Ideal.absNorm a = n}) :
      F ⟨n,a⟩ = 1 / (n : ℂ) ^ s := by
    change 1 / (Ideal.absNorm a.1 : ℂ) ^ s = _
    rw [a.2]
  change (∑' a : {a : Ideal (𝓞 K) // Ideal.absNorm a = n}, F ⟨n,a⟩) = _
  rw [show (∑' a : {a : Ideal (𝓞 K) // Ideal.absNorm a = n}, F ⟨n,a⟩) =
    ∑' _a : {a : Ideal (𝓞 K) // Ideal.absNorm a = n}, 1 / (n : ℂ) ^ s from tsum_congr he]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  by_cases hn : n = 0
  · subst n
    simp [_root_.LSeries.term_zero, hs0]
  · rw [_root_.LSeries.term_of_ne_zero hn]
    ring

private theorem norm_ne_zero_of_nonzero_ideal (a : (Ideal (𝓞 K))⁰) :
    Ideal.absNorm (a : Ideal (𝓞 K)) ≠ 0 :=
  Ideal.absNorm_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp a.2)

private theorem weightedSummable (χ : (Ideal (𝓞 K))⁰ → ℂ)
    (hχ : ∀ a, ‖χ a‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun a : (Ideal (𝓞 K))⁰ ↦ ‖χ a / (Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s‖) := by
  refine Summable.of_nonneg_of_le (fun a ↦ norm_nonneg _) ?_ ((summable_inverse_absNorm_rpow K hs).subtype (↑((Ideal (𝓞 K))⁰) : Set (Ideal (𝓞 K))))
  intro a
  change _ ≤ (Ideal.absNorm (a : Ideal (𝓞 K)) : ℝ) ^ (-s.re)
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (norm_ne_zero_of_nonzero_ideal a)), Real.rpow_neg (Nat.cast_nonneg _)]
  simpa [one_div] using div_le_div_of_nonneg_right (hχ a) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private def eulerIndexEquiv :
    {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal} ≃ HeightOneSpectrum (𝓞 K) where
  toFun p := ⟨p.1.1, p.2.isPrime, mem_nonZeroDivisors_iff_ne_zero.mp p.1.2⟩
  invFun p := ⟨⟨p.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr p.ne_bot⟩, p.isMaximal⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv p := HeightOneSpectrum.ext rfl

theorem dirichletLSeries_eq_euler {s : ℂ} (hs : 1 < s.re)
    (χ : (Ideal (𝓞 K))⁰ →* ℂ) (hχ : ∀ a, ‖χ a‖ ≤ 1) :
    dirichletLSeries χ s =
      ∏' p : HeightOneSpectrum (𝓞 K), (1 - χ p.toNonZeroIdeal / (Ideal.absNorm p.asIdeal : ℂ) ^ s)⁻¹ := by
  unfold dirichletLSeries
  rw [NumberField.Ideal.dirichletSeriesOfIdeal_eq_eulerProduct χ (fun _ _ _ ↦ map_mul χ _ _) s
    (weightedSummable χ hχ hs)]
  refine Eq.trans ?_ ((eulerIndexEquiv (K := K)).tprod_eq _)
  apply tprod_congr
  intro p
  let P := (eulerIndexEquiv (K := K)) p
  change (∑' n : ℕ, χ (P.toNonZeroIdeal ^ n) / (Ideal.absNorm P.asIdeal : ℂ) ^ ((n : ℂ) * s)) = _
  simp_rw [map_pow, Complex.cpow_nat_mul, ← div_pow]
  apply tsum_geometric_of_norm_lt_one
  have hp1 : 1 < Ideal.absNorm P.asIdeal :=
    lt_of_le_of_ne (Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors P.toNonZeroIdeal))
      (fun h ↦ P.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (lt_trans Nat.zero_lt_one hp1)]
  apply (div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast lt_trans Nat.zero_lt_one hp1) _)).mpr
  exact (hχ _).trans_lt (Real.one_lt_rpow (by exact_mod_cast hp1) (by linarith))

end NumberField
