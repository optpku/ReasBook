/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_7
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Theorem 19.2.8: bounds and asymptotic for `Π_F(ℓ)`

For a finite field `F` with `q = Fintype.card F` and every `ℓ ≥ 1`, the count
`Π_F(ℓ) = Polynomial.numberOfMonicIrreducibles F ℓ` of monic irreducible polynomials of
degree `ℓ` satisfies `q ^ ℓ / (2ℓ) ≤ Π_F(ℓ) ≤ q ^ ℓ / ℓ`, and
`Π_F(ℓ) = q ^ ℓ / ℓ + O(q ^ (ℓ / 2) / ℓ)`.

The inequality is stated as two atomic inequalities over `ℕ`, cleared of division.
The asymptotic is stated in the composable difference form
`Π_F(ℓ) - q ^ ℓ / ℓ = O(q ^ (ℓ / 2) / ℓ)`, with a bridge recovering the literal
additive source wording. The source PDF numbers this result Theorem 19.12.
-/

@[expose] public section

universe u

open Polynomial Filter Asymptotics

namespace Ch19

/-- Theorem 19.2.8 (1): the lower bound of
(19.2). For every `ℓ ≥ 1` and every finite field `F` with `q = Fintype.card F`,
`q ^ ℓ ≤ 2 * ℓ * Π_F(ℓ)`, i.e. `q ^ ℓ / (2ℓ) ≤ Π_F(ℓ)`. -/
theorem pow_le_two_mul_mul_numberOfMonicIrreducibles (F : Type u) [Field F] [Fintype F]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Fintype.card F ^ ℓ ≤ 2 * ℓ * Polynomial.numberOfMonicIrreducibles F ℓ :=
  by
    let q := Fintype.card F
    let a (d : ℕ) := d * Polynomial.numberOfMonicIrreducibles F d
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hsplit : (∑ d ∈ ℓ.divisors.erase ℓ, a d) + a ℓ = q ^ ℓ := by
      rw [Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
      exact (card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles F ℓ (by omega)).symm
    have hub (d : ℕ) (hd : 0 < d) : a d ≤ q ^ d := by
      rw [card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles F d hd]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)
    have hsub : ℓ.divisors.erase ℓ ⊆ Finset.range (ℓ / 2 + 1) := by
      intro d hd
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
      have hdvd := (Nat.mem_divisors.mp hmem).1
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by
        by_contra h
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · rw [mul_zero] at hk
          omega
        · rw [mul_one] at hk
          exact hne hk.symm
      have hh : d * 2 ≤ ℓ := hk ▸ Nat.mul_le_mul_left d hk2
      exact Finset.mem_range.mpr (by omega)
    have hsum (k : ℕ) : (∑ d ∈ Finset.range (k + 1), q ^ d) ≤ 2 * q ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hmul : 2 * q ^ k ≤ q ^ k * q := by
          simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left (q ^ k) hq
        omega
    have hbound : (∑ d ∈ ℓ.divisors.erase ℓ, a d) ≤ 2 * q ^ (ℓ / 2) := by
      calc
        _ ≤ ∑ d ∈ ℓ.divisors.erase ℓ, q ^ d := by
          apply Finset.sum_le_sum
          intro d hd
          apply hub
          exact Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)) (by omega)
        _ ≤ ∑ d ∈ Finset.range (ℓ / 2 + 1), q ^ d := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
        _ ≤ _ := hsum _
    change q ^ ℓ ≤ 2 * ℓ * Polynomial.numberOfMonicIrreducibles F ℓ
    have hhalf : 2 * (∑ d ∈ ℓ.divisors.erase ℓ, a d) ≤ q ^ ℓ := by
      rcases (show ℓ = 1 ∨ ℓ = 2 ∨ 3 ≤ ℓ by omega) with h | h | h
      · subst ℓ
        simp
      · subst ℓ
        have hdiv : (2 : ℕ).divisors.erase 2 = {1} := by decide
        rw [hdiv, Finset.sum_singleton]
        have hh := hub 1 (by omega)
        simp only [pow_one] at hh
        have hm : 2 * q ≤ q ^ 2 := by
          simpa only [pow_two, Nat.mul_comm 2] using Nat.mul_le_mul_left q hq
        omega
      · have hj : 2 + ℓ / 2 ≤ ℓ := by omega
        have hq2 : 4 ≤ q ^ 2 := by exact Nat.pow_le_pow_left hq 2
        have hm : 2 * (2 * q ^ (ℓ / 2)) ≤ q ^ (2 + ℓ / 2) := by
          rw [pow_add]
          simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (q ^ (ℓ / 2)) hq2
        exact (Nat.mul_le_mul_left 2 hbound).trans (hm.trans (Nat.pow_le_pow_right (by omega) hj))
    change 2 * _ ≤ _ at hhalf
    rw [Nat.mul_assoc]
    change q ^ ℓ ≤ 2 * a ℓ
    omega

/-- Theorem 19.2.8 (2): the upper bound of
(19.2). For every `ℓ ≥ 1` and every finite field `F` with `q = Fintype.card F`,
`ℓ * Π_F(ℓ) ≤ q ^ ℓ`, i.e. `Π_F(ℓ) ≤ q ^ ℓ / ℓ`. -/
theorem mul_numberOfMonicIrreducibles_le_pow (F : Type u) [Field F] [Fintype F]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ℓ * Polynomial.numberOfMonicIrreducibles F ℓ ≤ Fintype.card F ^ ℓ :=
  by
    have hmem : ℓ ∈ ℓ.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    rw [card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles F ℓ (by omega)]
    exact Finset.single_le_sum (f := fun k ↦ k * Polynomial.numberOfMonicIrreducibles F k)
      (fun _ _ ↦ Nat.zero_le _) hmem

/-- Theorem 19.2.8 (3): the asymptotic
estimate (19.3) in difference form,
`Π_F(ℓ) - q ^ ℓ / ℓ = O(q ^ (ℓ / 2) / ℓ)`, equivalently
`Π_F(ℓ) = q ^ ℓ / ℓ + O(q ^ (ℓ / 2) / ℓ)` for a fixed finite field `F`. -/
theorem numberOfMonicIrreducibles_sub_div_isBigO (F : Type u) [Field F] [Fintype F] :
    (fun ℓ : ℕ ↦ (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) -
        (Fintype.card F : ℝ) ^ ℓ / (ℓ : ℝ)) =O[atTop]
      (fun ℓ : ℕ ↦ (Fintype.card F : ℝ) ^ (ℓ / 2) / (ℓ : ℝ)) :=
  by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with ℓ hℓ
    let q := Fintype.card F
    let a (d : ℕ) := d * Polynomial.numberOfMonicIrreducibles F d
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hsplit : (∑ d ∈ ℓ.divisors.erase ℓ, a d) + a ℓ = q ^ ℓ := by
      rw [Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
      exact (card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles F ℓ (by omega)).symm
    have hub (d : ℕ) (hd : 0 < d) : a d ≤ q ^ d := by
      rw [card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles F d hd]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)
    have hsub : ℓ.divisors.erase ℓ ⊆ Finset.range (ℓ / 2 + 1) := by
      intro d hd
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
      have hdvd := (Nat.mem_divisors.mp hmem).1
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by
        by_contra h
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · rw [mul_zero] at hk
          omega
        · rw [mul_one] at hk
          exact hne hk.symm
      have hh : d * 2 ≤ ℓ := hk ▸ Nat.mul_le_mul_left d hk2
      exact Finset.mem_range.mpr (by omega)
    have hsum (k : ℕ) : (∑ d ∈ Finset.range (k + 1), q ^ d) ≤ 2 * q ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hmul : 2 * q ^ k ≤ q ^ k * q := by
          simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left (q ^ k) hq
        omega
    have hbound : (∑ d ∈ ℓ.divisors.erase ℓ, a d) ≤ 2 * q ^ (ℓ / 2) := by
      calc
        _ ≤ ∑ d ∈ ℓ.divisors.erase ℓ, q ^ d := by
          apply Finset.sum_le_sum
          intro d hd
          apply hub
          exact Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)) (by omega)
        _ ≤ ∑ d ∈ Finset.range (ℓ / 2 + 1), q ^ d := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
        _ ≤ _ := hsum _
    have hn : 0 ≤ (Fintype.card F : ℝ) ^ (ℓ / 2) / (ℓ : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, ← mul_div_assoc]
    have hpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hcast : (↑(∑ d ∈ ℓ.divisors.erase ℓ, a d) : ℝ) +
        (ℓ : ℝ) * (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) = (q : ℝ) ^ ℓ := by
      exact_mod_cast hsplit
    have hcastbound : (↑(∑ d ∈ ℓ.divisors.erase ℓ, a d) : ℝ) ≤ 2 * (q : ℝ) ^ (ℓ / 2) := by
      exact_mod_cast hbound
    have hle : (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) ≤ (q : ℝ) ^ ℓ / (ℓ : ℝ) := by
      apply (le_div_iff₀ hpos).2
      have hnn : (0 : ℝ) ≤ ↑(∑ d ∈ ℓ.divisors.erase ℓ, a d) := Nat.cast_nonneg _
      linarith only [hcast, hnn, mul_comm (ℓ : ℝ) (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ)]
    rw [abs_of_nonpos (sub_nonpos.2 hle)]
    change -((Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) - (q : ℝ) ^ ℓ / (ℓ : ℝ)) ≤
      2 * (q : ℝ) ^ (ℓ / 2) / (ℓ : ℝ)
    apply (le_div_iff₀ hpos).2
    calc
      _ = (q : ℝ) ^ ℓ - (ℓ : ℝ) * (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) := by
        field_simp
        ring
      _ ≤ _ := by linarith only [hcast,hcastbound]

/-- Theorem 19.2.8 (3), additive form: there is an error term `ε` such that
`Π_F(ℓ) = q ^ ℓ / ℓ + ε ℓ` eventually and the full error
`Π_F(ℓ) - (q ^ ℓ / ℓ + ε ℓ)` is `O(q ^ (ℓ / 2) / ℓ)`. -/
theorem exists_numberOfMonicIrreducibles_add_isBigO (F : Type u) [Field F] [Fintype F] :
    ∃ ε : ℕ → ℝ,
      ε =O[atTop] (fun ℓ : ℕ ↦ (Fintype.card F : ℝ) ^ (ℓ / 2) / (ℓ : ℝ)) ∧
      ∀ᶠ ℓ in atTop,
        (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) =
          (Fintype.card F : ℝ) ^ ℓ / (ℓ : ℝ) + ε ℓ := by
            refine ⟨fun ℓ ↦ (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) -
              (Fintype.card F : ℝ) ^ ℓ / (ℓ : ℝ), numberOfMonicIrreducibles_sub_div_isBigO F, ?_⟩
            exact Filter.Eventually.of_forall (fun ℓ ↦ by ring)

/-- Uniform form of (19.3), over both the field size and the degree. -/
theorem numberOfMonicIrreducibles_uniform_error :
    ∀ (F : Type u) [Field F] [Fintype F] (ℓ : ℕ), 1 ≤ ℓ →
      |(Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) -
        (Fintype.card F : ℝ) ^ ℓ / (ℓ : ℝ)| ≤
        2 * (Fintype.card F : ℝ) ^ (ℓ / 2) / (ℓ : ℝ) := by
          intro F _ _ ℓ hℓ
          let q := Fintype.card F
          let a (d : ℕ) := d * Polynomial.numberOfMonicIrreducibles F d
          have hq : 2 ≤ q := Fintype.one_lt_card
          have hsplit : (∑ d ∈ ℓ.divisors.erase ℓ, a d) + a ℓ = q ^ ℓ := by
            rw [Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
            exact (card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles F ℓ (by omega)).symm
          have hub (d : ℕ) (hd : 0 < d) : a d ≤ q ^ d := by
            rw [card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles F d hd]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)
          have hsub : ℓ.divisors.erase ℓ ⊆ Finset.range (ℓ / 2 + 1) := by
            intro d hd
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
            have hdvd := (Nat.mem_divisors.mp hmem).1
            obtain ⟨k, hk⟩ := hdvd
            have hk2 : 2 ≤ k := by
              by_contra h
              have hk01 : k = 0 ∨ k = 1 := by omega
              rcases hk01 with rfl | rfl
              · rw [mul_zero] at hk
                omega
              · rw [mul_one] at hk
                exact hne hk.symm
            have hh : d * 2 ≤ ℓ := hk ▸ Nat.mul_le_mul_left d hk2
            exact Finset.mem_range.mpr (by omega)
          have hsum (k : ℕ) : (∑ d ∈ Finset.range (k + 1), q ^ d) ≤ 2 * q ^ k := by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, pow_succ]
              have hmul : 2 * q ^ k ≤ q ^ k * q := by
                simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left (q ^ k) hq
              omega
          have hbound : (∑ d ∈ ℓ.divisors.erase ℓ, a d) ≤ 2 * q ^ (ℓ / 2) := by
            calc
              _ ≤ ∑ d ∈ ℓ.divisors.erase ℓ, q ^ d := by
                apply Finset.sum_le_sum
                intro d hd
                apply hub
                exact Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)) (by omega)
              _ ≤ ∑ d ∈ Finset.range (ℓ / 2 + 1), q ^ d := by
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
              _ ≤ _ := hsum _
          have hpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
          have hcast : (↑(∑ d ∈ ℓ.divisors.erase ℓ, a d) : ℝ) +
              (ℓ : ℝ) * (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) = (q : ℝ) ^ ℓ := by
            exact_mod_cast hsplit
          have hcastbound : (↑(∑ d ∈ ℓ.divisors.erase ℓ, a d) : ℝ) ≤ 2 * (q : ℝ) ^ (ℓ / 2) := by
            exact_mod_cast hbound
          have hle : (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) ≤ (q : ℝ) ^ ℓ / (ℓ : ℝ) := by
            apply (le_div_iff₀ hpos).2
            have hnn : (0 : ℝ) ≤ ↑(∑ d ∈ ℓ.divisors.erase ℓ, a d) := Nat.cast_nonneg _
            linarith only [hcast, hnn, mul_comm (ℓ : ℝ) (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ)]
          rw [abs_of_nonpos (sub_nonpos.2 hle)]
          change -((Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) - (q : ℝ) ^ ℓ / (ℓ : ℝ)) ≤
            2 * (q : ℝ) ^ (ℓ / 2) / (ℓ : ℝ)
          apply (le_div_iff₀ hpos).2
          calc
            _ = (q : ℝ) ^ ℓ - (ℓ : ℝ) * (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) := by
              field_simp
              ring
            _ ≤ _ := by linarith only [hcast,hcastbound]

end Ch19

end
