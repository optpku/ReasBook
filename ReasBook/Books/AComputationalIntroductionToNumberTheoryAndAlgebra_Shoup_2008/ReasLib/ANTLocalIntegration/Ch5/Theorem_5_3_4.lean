/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_PrimeSums
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch5.Theorem_5_3_2
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch5.Theorem_5_3_3
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem 5.3.4: Mertens' theorem

Source (Shoup, §5.3, printed there as "Theorem 5.13"): the Euler product over the primes up to `x`
satisfies `∏_{p ≤ x} (1 - 1/p) = Θ(1/log x)` as `x → ∞`.

The finite product is the concrete owner `Nat.prodOneSubPrimeReciprocal x` from
`Ch5/Theorem_5_7_1_PrimeSums.lean` (a finset product over the canonical primes `p ≤ ⌊x⌋₊`), the
book's `log` is `Real.log`, and `Θ` is `Asymptotics.IsTheta` along `Filter.atTop` on `ℝ`, as in the
chapter's other estimates. The one-sided `O` halves and an explicit two-sided constant form are
recorded as companions.

The sharper asymptotic constant (`∏_{p ≤ x} (1 - 1/p) ~ B₁ / log x`, Exercise 5.12, owner
`Nat.mertensConstantB₁`) is strictly stronger than the source theorem and is not asserted here.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Theorem 5.3.4 (source: Theorem 5.13, Mertens' theorem): the Euler product
`∏_{p ≤ x} (1 - 1/p)` over the primes up to `x`, realized as
`Nat.prodOneSubPrimeReciprocal x`, is `Θ(1/log x)` along `x → ∞`. -/
theorem prodOneSubPrimeReciprocal_isTheta_one_div_log :
    IsTheta atTop (fun x : ℝ ↦ prodOneSubPrimeReciprocal x)
      (fun x : ℝ ↦ 1 / Real.log x) :=
  by
    have mertensSumReciprocalUpper :
        ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
          sumPrimeReciprocals x ≤ Real.log (Real.log x) + K := by
      classical
      obtain ⟨C, hC, hb⟩ := sumPrimeLogDiv_sub_log_isBigO_one.exists_pos
      obtain ⟨a, ha⟩ := eventually_atTop.mp hb.bound
      let A := max a 2
      have hnonneg (x : ℝ) : 0 ≤ sumPrimeLogDiv x := by
        rw [sumPrimeLogDiv_def]
        apply Finset.sum_nonneg
        intro p hp
        have hp' : (1 : ℝ) < p := by exact_mod_cast one_lt_of_mem_primesLE hp
        exact _root_.div_nonneg (Real.log_pos hp').le (Nat.cast_nonneg p)
      let D := C + sumPrimeLogDiv A
      have hweight (x : ℝ) (hx : 2 ≤ x) : sumPrimeLogDiv x ≤ Real.log x + D := by
        by_cases hax : A ≤ x
        · have ha' := ha x ((le_max_left a 2).trans hax)
          simp only [Real.norm_eq_abs, norm_one, mul_one] at ha'
          have h := (abs_le.mp ha').2
          dsimp [D]
          linarith [hnonneg A]
        · have hsub := primesLE_mono (Nat.floor_mono (le_of_not_ge hax))
          have hmono : sumPrimeLogDiv x ≤ sumPrimeLogDiv A := by
            rw [sumPrimeLogDiv_def, sumPrimeLogDiv_def]
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro p hp _
            have hp' : (1 : ℝ) < p := by exact_mod_cast one_lt_of_mem_primesLE hp
            exact _root_.div_nonneg (Real.log_pos hp').le (Nat.cast_nonneg p)
          have hxl : 0 ≤ Real.log x := (Real.log_pos (by linarith)).le
          dsimp [D]
          linarith
      let c (p : ℕ) := if p.Prime then Real.log (p : ℝ) / p else 0
      let g (x : ℝ) := 1 / Real.log x
      let G (i : ℕ) := Real.log (Real.log (i : ℝ)) - D * g i
      have hlog (i : ℕ) (hi : 2 ≤ i) : 0 < Real.log (i : ℝ) := by
        apply Real.log_pos
        exact_mod_cast (show 1 < i by omega)
      have hcoeff (i : ℕ) :
          abelStepFunction c 2 (i : ℝ) = sumPrimeLogDiv (i : ℝ) := by
        rw [abelStepFunction_apply_nat, sumPrimeLogDiv_def, Nat.floor_natCast,
          primesLE_eq_filter_Icc_two, Finset.sum_filter]
      have hsum (x : ℝ) :
          ∑ i ∈ Finset.Icc 2 ⌊x⌋₊, c i * g i = sumPrimeReciprocals x := by
        rw [sumPrimeReciprocals, primesLE_eq_filter_Icc_two, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hpp : p.Prime
        · simp only [c, hpp, if_true, g]
          have hLp : Real.log (p : ℝ) ≠ 0 := (hlog p (Finset.mem_Icc.mp hp).1).ne'
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
          field_simp
        · simp [c, hpp]
      have hpart (i : ℕ) (hi : 2 ≤ i) :
          sumPrimeLogDiv (i : ℝ) * (g i - g (i + 1 : ℝ)) ≤ G (i+1) - G i := by
        have hi' : 2 ≤ i + 1 := by omega
        have hl := hlog i hi
        have hl' : 0 < Real.log ((i : ℝ) + 1) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hlog (i+1) hi'
        have hlm : Real.log (i : ℝ) ≤ Real.log ((i : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by linarith)
        have hgd : 0 ≤ g i - g (i + 1 : ℝ) := by
          dsimp [g]
          rw [one_div, one_div]
          exact sub_nonneg.mpr ((inv_le_inv₀ hl' hl).2 hlm)
        have hbi : (2 : ℝ) ≤ i := by exact_mod_cast hi
        have hlograt := Real.log_le_sub_one_of_pos (_root_.div_pos hl hl')
        rw [Real.log_div hl.ne' hl'.ne'] at hlograt
        calc
          _ ≤ (Real.log (i : ℝ) + D) * (g i - g (i + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hweight i hbi) hgd
          _ = 1 - Real.log (i : ℝ) / Real.log ((i : ℝ) + 1) + D * (g i - g (i + 1 : ℝ)) := by
            dsimp [g]
            field_simp
          _ ≤ _ := by
            dsimp [G]
            simp only [Nat.cast_add, Nat.cast_one]
            linarith
      have htel : ∀ n : ℕ, 2 ≤ n →
          (∑ i ∈ Finset.Ico 2 n, (G (i+1) - G i)) = G n - G 2 := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          rw [Finset.sum_Ico_succ_top hn, ih]
          ring
      refine ⟨1 - G 2, ?_⟩
      intro x hx
      let n := ⌊x⌋₊
      have hn : 2 ≤ n := (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by simpa using hx)
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl := hlog n hn
      have hx0 : 0 ≤ x := by linarith
      have hlognx : Real.log (n : ℝ) ≤ Real.log x :=
        Real.log_le_log (by linarith) (Nat.floor_le hx0)
      have hstep :
          sumPrimeReciprocals x =
            (∑ i ∈ Finset.Ico 2 n, sumPrimeLogDiv (i : ℝ) * (g i - g (i + 1 : ℝ))) +
            sumPrimeLogDiv (n : ℝ) * g n := by
        have hs : (∑ i ∈ Finset.Icc 2 n, c i * g i) = sumPrimeReciprocals x := hsum x
        rw [← hs]
        simpa only [hcoeff] using abel_partial_summation c g 2 n hn
      rw [hstep]
      have hfirst :
          (∑ i ∈ Finset.Ico 2 n, sumPrimeLogDiv (i : ℝ) * (g i - g (i + 1 : ℝ))) ≤
          G n - G 2 := by
        rw [← htel n hn]
        exact Finset.sum_le_sum (fun i hi ↦ hpart i (Finset.mem_Ico.mp hi).1)
      have hlast : sumPrimeLogDiv (n : ℝ) * g n ≤ 1 + D * g n := by
        calc
          _ ≤ (Real.log (n : ℝ) + D) * g n :=
            mul_le_mul_of_nonneg_right (hweight n hnR) (_root_.div_nonneg zero_le_one hl.le)
          _ = _ := by
            dsimp [g]
            field_simp
      have hll := Real.log_le_log hl hlognx
      dsimp [G] at hfirst ⊢
      linarith
    have mertensProductPos (x : ℝ) : 0 < prodOneSubPrimeReciprocal x := by
      rw [prodOneSubPrimeReciprocal]
      refine Finset.prod_pos (fun p hp ↦ sub_pos.mpr ?_)
      rw [one_div]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp)
    have mertensProductLower :
        ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → 1 / Real.log x ≤ C * prodOneSubPrimeReciprocal x := by
      classical
      obtain ⟨K, hK⟩ := mertensSumReciprocalUpper
      let T : ℝ := ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹
      let B := K + 2 * T
      refine ⟨Real.exp B, Real.exp_pos _, ?_⟩
      intro x hx
      have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
      have hP := mertensProductPos x
      let s := primesLE ⌊x⌋₊
      let u (p : ℕ) := 1 / (p : ℝ)
      have hhu (p : ℕ) (hp : p ∈ s) : u p ≤ 1/2 := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
        dsimp [u]
        rw [one_div, one_div]
        exact (inv_le_inv₀ (by linarith) (by norm_num)).2 hp2
      have hpos (p : ℕ) (hp : p ∈ s) : 0 < 1 - u p :=
        sub_pos.mpr (lt_of_le_of_lt (hhu p hp) (by norm_num))
      have hexp (p : ℕ) (hp : p ∈ s) : -Real.log (1 - u p) ≤ u p + 2 * (u p)^2 := by
        have hu := hhu p hp
        have hpu := hpos p hp
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpu)
        rw [Real.log_inv] at h
        refine h.trans ?_
        have hv : (1 - u p)⁻¹ - 1 = u p / (1 - u p) := by
          field_simp
          ring
        rw [hv, div_le_iff₀ hpu]
        nlinarith [mul_nonneg (sq_nonneg (u p)) (show 0 ≤ 1 - 2 * u p by linarith)]
      have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      have hsq : (∑ p ∈ s, (u p)^2) ≤ T := by
        simpa only [u, one_div, inv_pow] using
          hs.sum_le_tsum s (fun p _ ↦ by positivity)
      have hlogP : -Real.log (prodOneSubPrimeReciprocal x) ≤ Real.log (Real.log x) + B := by
        rw [prodOneSubPrimeReciprocal, Real.log_prod (fun p hp ↦ (hpos p hp).ne'),
          ← Finset.sum_neg_distrib]
        change (∑ p ∈ s, -Real.log (1 - u p)) ≤ _
        calc
          _ ≤ ∑ p ∈ s, (u p + 2 * (u p)^2) := Finset.sum_le_sum hexp
          _ = sumPrimeReciprocals x + 2 * ∑ p ∈ s, (u p)^2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, sumPrimeReciprocals]
          _ ≤ _ := by
            dsimp [B]
            linarith [hK x hx]
      calc
        _ = Real.exp (-Real.log (Real.log x)) := by rw [Real.exp_neg, Real.exp_log hxlog, one_div]
        _ ≤ Real.exp (B + Real.log (prodOneSubPrimeReciprocal x)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hP]
    have mertensProductUpper (x : ℝ) (hx : 2 ≤ x) :
        prodOneSubPrimeReciprocal x ≤ 1 / Real.log x := by
      classical
      let f : ℕ →* ℝ :=
        { toFun := fun n ↦ (n : ℝ)⁻¹
          map_one' := by simp
          map_mul' := by
            intro n m
            simp [Nat.cast_mul, mul_comm] }
      have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
        change ‖(p : ℝ)⁻¹‖ < 1
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
        apply inv_lt_one_of_one_lt₀
        exact_mod_cast hp.one_lt
      let n := ⌊x⌋₊
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      obtain ⟨hs, hprod⟩ :=
        EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := f) hf (n + 1)
      have hs' : Summable (fun m : (n + 1).smoothNumbers ↦ (m.val : ℝ)⁻¹) := by
        refine hs.congr (fun m ↦ ?_)
        change ‖(m.val : ℝ)⁻¹‖ = _
        simpa only [Real.norm_eq_abs] using abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m.val))
      let e : Fin n ↪ (n + 1).smoothNumbers :=
        ⟨fun i ↦ ⟨i.val + 1, Nat.mem_smoothNumbers_of_lt (by omega) (by omega)⟩,
          fun a b h ↦ Fin.ext (Nat.add_right_cancel (congrArg Subtype.val h))⟩
      have hsum := hs'.sum_le_tsum
        ((Finset.univ : Finset (Fin n)).map e) (fun i _ ↦ inv_nonneg.mpr (Nat.cast_nonneg i.val))
      simp only [Finset.sum_map, e, Function.Embedding.coeFn_mk] at hsum
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (↑(i+1) : ℝ)⁻¹) n] at hsum
      have hcompare : (harmonic n : ℝ) ≤ (prodOneSubPrimeReciprocal x)⁻¹ := by
        calc
          (harmonic n : ℝ) = ∑ i ∈ Finset.range n, (↑(i+1) : ℝ)⁻¹ := by
            simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          _ ≤ ∑' m : (n + 1).smoothNumbers, (m.val : ℝ)⁻¹ := hsum
          _ = ∏ p ∈ (n + 1).primesBelow, (1 - f p)⁻¹ := hprod.tsum_eq
          _ = (prodOneSubPrimeReciprocal x)⁻¹ := by
            rw [Finset.prod_inv_distrib, prodOneSubPrimeReciprocal]
            simp only [one_div]
            rfl
      have hP := mertensProductPos x
      have hH : Real.log x ≤ (harmonic n : ℝ) := log_le_harmonic_floor x (by linarith)
      have hup := (inv_le_inv₀ (inv_pos.mpr hP) hlog).2 (hH.trans hcompare)
      simpa only [inv_inv, one_div] using hup
    have mertensUpperBigO :
        IsBigO atTop prodOneSubPrimeReciprocal (fun x : ℝ ↦ 1 / Real.log x) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hLp : 0 < Real.log x := Real.log_pos (by linarith)
      simpa [Real.norm_eq_abs, abs_of_pos (mertensProductPos x), one_div, abs_of_pos hLp] using
        mertensProductUpper x hx
    have mertensLowerBigO :
        IsBigO atTop (fun x : ℝ ↦ 1 / Real.log x) prodOneSubPrimeReciprocal := by
      obtain ⟨C, hCp, hC⟩ := mertensProductLower
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hLp : 0 < Real.log x := Real.log_pos (by linarith)
      simpa [Real.norm_eq_abs, abs_of_pos (mertensProductPos x), one_div, abs_of_pos hLp] using hC x hx
    exact ⟨mertensUpperBigO, mertensLowerBigO⟩

/-- Upper-order half of Theorem 5.3.4: the Euler product `∏_{p ≤ x} (1 - 1/p)` is `O(1/log x)`,
i.e. bounded by a constant multiple of `1/log x` for all sufficiently large `x`. -/
theorem prodOneSubPrimeReciprocal_isBigO_one_div_log :
    IsBigO atTop (fun x : ℝ ↦ prodOneSubPrimeReciprocal x)
      (fun x : ℝ ↦ 1 / Real.log x) :=
  prodOneSubPrimeReciprocal_isTheta_one_div_log.1

/-- Lower-order half of Theorem 5.3.4: `1/log x` is `O(∏_{p ≤ x} (1 - 1/p))`, the direction
asserting that the Euler product is not asymptotically smaller than `1/log x`. -/
theorem one_div_log_isBigO_prodOneSubPrimeReciprocal :
    IsBigO atTop (fun x : ℝ ↦ 1 / Real.log x)
      (fun x : ℝ ↦ prodOneSubPrimeReciprocal x) :=
  prodOneSubPrimeReciprocal_isTheta_one_div_log.2

/-- Theorem 5.3.4 in explicit two-sided constant form: there are positive real constants `c₁, c₂`
with `c₁ * (1/log x) ≤ ∏_{p ≤ x} (1 - 1/p) ≤ c₂ * (1/log x)` for all sufficiently large `x`.
This is the readable numeric reading of `Nat.prodOneSubPrimeReciprocal_isTheta_one_div_log`. -/
theorem prodOneSubPrimeReciprocal_isThetaWith_one_div_log :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ x : ℝ in atTop,
        c₁ * (1 / Real.log x) ≤ prodOneSubPrimeReciprocal x ∧
          prodOneSubPrimeReciprocal x ≤ c₂ * (1 / Real.log x) :=
  by
    obtain ⟨A, hA, hA'⟩ := prodOneSubPrimeReciprocal_isTheta_one_div_log.1.exists_pos
    obtain ⟨B, hB, hB'⟩ := prodOneSubPrimeReciprocal_isTheta_one_div_log.2.exists_pos
    refine ⟨B⁻¹, A, inv_pos.mpr hB, hA, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ), hA'.bound, hB'.bound] with x hx hupper hlower
    have hP : 0 < prodOneSubPrimeReciprocal x := by
      rw [prodOneSubPrimeReciprocal]
      refine Finset.prod_pos (fun p hp ↦ sub_pos.mpr ?_)
      rw [one_div]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp)
    have hq : 0 < 1 / Real.log x := _root_.div_pos zero_lt_one (Real.log_pos (by linarith))
    simp only [Real.norm_eq_abs, abs_of_pos hP, abs_of_pos hq] at hupper hlower
    exact ⟨(inv_mul_le_iff₀ hB).2 hlower, hupper⟩

end Nat
