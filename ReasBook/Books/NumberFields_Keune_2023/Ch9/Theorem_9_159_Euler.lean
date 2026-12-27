/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Theorem_8_70
public import NumberFields_Keune_2023.Ch8.Proposition_8_80
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NFQuarter
open NumberField Finset
open scoped NumberField nonZeroDivisors

-- Norm-fibre summation, as in the private argument of Ch8.Corollary_8_90.
set_option maxHeartbeats 1600000 in
theorem dedekindZeta_ofReal_eq (K : Type*) [Field K] [NumberField K] {s : ℝ}
    (hs : 1 < s) :
    dedekindZeta K (s : ℂ) =
      ((∑' a : Ideal (𝓞 K), (Ideal.absNorm a : ℝ) ^ (-s) : ℝ) : ℂ) := by
  classical
  let f (a : Ideal (𝓞 K)) := (Ideal.absNorm a : ℝ) ^ (-s)
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  have h : Summable (f ∘ e) := e.summable_iff.mpr (summable_inverse_absNorm_rpow K hs)
  have hfib (n : ℕ) (a : {a : Ideal (𝓞 K) // Ideal.absNorm a = n}) :
      (f (e ⟨n, a⟩)) = (n : ℝ) ^ (-s) := by
    change (Ideal.absNorm a.1 : ℝ) ^ (-s) = _
    rw [a.property]
  have hfinit (n : ℕ) : Finite {a : Ideal (𝓞 K) // Ideal.absNorm a = n} :=
    Ideal.finite_setOf_absNorm_eq n
  change _ = ((∑' a, f a : ℝ) : ℂ)
  have hh : (∑' a : (Σ n, {x : Ideal (𝓞 K) // Ideal.absNorm x = n}), f (e a)) =
      ∑' n : ℕ, ∑' a : {x : Ideal (𝓞 K) // Ideal.absNorm x = n}, f (e ⟨n, a⟩) :=
    h.tsum_sigma' (fun n => by letI := hfinit n; exact Summable.of_finite)
  rw [← e.tsum_eq f, hh]
  simp_rw [hfib]
  rw [Complex.ofReal_tsum]
  unfold dedekindZeta LSeries
  refine tsum_congr fun n => ?_
  letI := hfinit n
  letI := Fintype.ofFinite {a : Ideal (𝓞 K) // Ideal.absNorm a = n}
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Complex.ofReal_mul]
  by_cases hn : n = 0
  · subst n
    simp [_root_.LSeries.term_zero, Real.zero_rpow (by linarith : -s ≠ 0)]
  · rw [_root_.LSeries.term_of_ne_zero hn, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv,
      Complex.ofReal_natCast, Complex.ofReal_natCast]

abbrev PrimeI (K : Type*) [Field K] [NumberField K] :=
  {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal}

lemma inv_pow (k : ℕ) (s : ℝ) :
    1 / (k:ℂ)^(s:ℂ) = ((k:ℝ)^(-s) : ℝ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_neg,Complex.ofReal_natCast,
    Complex.cpow_neg,one_div]

lemma local_series (k : ℕ) (hk : 1 < k) (s : ℝ) (hs : 1 < s) :
    (∑' n : ℕ, (1:ℂ) / (k:ℂ)^((n:ℂ)*s)) = (1 - (k:ℂ)^(-(s:ℂ)))⁻¹ := by
  have h : ‖(k:ℂ)^(-(s:ℂ))‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < k),Complex.neg_re,Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hk) (by linarith)
  rw [← tsum_geometric_of_norm_lt_one h]
  apply tsum_congr
  intro n
  rw [← Complex.cpow_nat_mul, mul_neg,Complex.cpow_neg,one_div]

set_option maxHeartbeats 1600000 in
lemma zeta_prod (K : Type*) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    HasProd (fun p : PrimeI K =>
      (1 - ((Ideal.absNorm p.val.val : ℕ):ℂ)^(-(s:ℂ)))⁻¹) (dedekindZeta K s) := by
  let f : Ideal (𝓞 K) → ℝ := fun I => (Ideal.absNorm I : ℝ)^(-s)
  have hw : Summable (fun I : (Ideal (𝓞 K))⁰ =>
      ‖(1:ℂ) / (Ideal.absNorm I.val : ℂ)^(s:ℂ)‖) := by
    refine ((summable_inverse_absNorm_rpow K hs).subtype _).congr ?_
    intro I
    rw [inv_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rfl
  have h := NumberField.Ideal.dirichletSeriesOfIdeal_hasProd_eulerProduct
    (K := K) (fun _ => 1) (by intro _ _ _;simp) (s:ℂ) hw
  have he : (∑' I : (Ideal (𝓞 K))⁰, (1:ℂ) / (Ideal.absNorm I.val : ℂ)^(s:ℂ)) =
      dedekindZeta K s := by
    rw [dedekindZeta_ofReal_eq K hs,Complex.ofReal_tsum]
    simp_rw [inv_pow]
    refine tsum_subtype_eq_of_support_subset (s := ((Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K)))) (f := fun I : Ideal (𝓞 K) => (((Ideal.absNorm I : ℝ)^(-s) : ℝ) : ℂ)) ?_
    intro I hI
    apply Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    intro hz
    exact hI (by simp [hz,Real.zero_rpow (by linarith : -s ≠ 0)])
  rw [he] at h
  convert! h using 1
  funext p
  apply Eq.symm
  apply local_series _ _ s hs
  have h0 := Ideal.absNorm_pos_of_nonZeroDivisors p.val
  have hn : Ideal.absNorm p.val.val ≠ 1 := by
    rw [Ne,Ideal.absNorm_eq_one_iff]
    exact p.property.ne_top
  omega
end NFQuarter
