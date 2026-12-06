/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_2_PrimeLogSum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# Mertens' weighted prime-log estimate (Theorem 5.3.2)

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.3 ("Mertens'
theorem"), Theorem 5.11, under the item label "Theorem 5.3.2":

`∑_{p ≤ x} (log p)/p = log x + O(1)`.

The sum is the concrete datum `Nat.sumPrimeLogDiv` and the claim is recorded as the equivalent
statement that `Nat.sumPrimeLogDiv x - Real.log x` is `O(1)` along `Filter.atTop` on `ℝ`. No proof
is written in this stage; the theorem body is `:= sorry`.
-/

@[expose] public section

open Filter

namespace Nat

/-- Theorem 5.3.2: `∑_{p ≤ x} (log p)/p = log x + O(1)`, i.e. the difference
`Nat.sumPrimeLogDiv x - Real.log x` is `O(1)` as `x → ∞`. The source's `O(1)` is
`Asymptotics.IsBigO Filter.atTop _ (fun _ : ℝ ↦ (1 : ℝ))`. -/
theorem sumPrimeLogDiv_sub_log_isBigO_one :
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦ sumPrimeLogDiv x - Real.log x) (fun _ : ℝ ↦ (1 : ℝ)) :=
  by
    have r9_mangoldt_factorial (n : ℕ) :
        (∑ d ∈ Finset.range (n + 1), ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d) = Real.log (n.factorial : ℝ) := by
      classical
      induction n with
      | zero => simp
      | succ n ih =>
        have lift (d : ℕ) : (((n + 1) / d : ℕ) : ℝ) =
            ((n / d : ℕ) : ℝ) + if d ∣ n + 1 then 1 else 0 := by
          by_cases hd : d ∣ n + 1
          · simp [Nat.succ_div_of_dvd hd, hd]
          · simp [Nat.succ_div_of_not_dvd hd, hd]
        have hf :
            ∑ d ∈ Finset.range (n + 1 + 1), ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d =
              ∑ d ∈ Finset.range (n + 1), ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
          rw [Finset.sum_range_succ, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
          simp
        have hv :
            ∑ d ∈ Finset.range (n + 1 + 1), (if d ∣ n + 1 then (1 : ℝ) else 0) * ArithmeticFunction.vonMangoldt d =
              Real.log ((n + 1 : ℕ) : ℝ) := by
          simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          rw [Nat.filter_dvd_eq_divisors (Nat.succ_ne_zero n), ArithmeticFunction.vonMangoldt_sum]
        change ∑ d ∈ Finset.range (n + 1 + 1), (((n + 1) / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d = _
        simp_rw [lift, add_mul, Finset.sum_add_distrib]
        rw [hf,ih,hv,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_comm]
    have r9_weighted_bound (n : ℕ) (hn : 1 ≤ n) :
        abs ((∑ d ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt d / (d : ℝ)) - Real.log n) ≤ Real.log 4 + 5 := by
      have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      let A : ℝ := ∑ d ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt d / (d : ℝ)
      let B : ℝ := ∑ d ∈ Finset.range (n + 1), ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d
      have hB : B = Real.log (n.factorial : ℝ) := r9_mangoldt_factorial n
      have hsum : (∑ d ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt d) = Chebyshev.psi (n : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        congr 1
        ext d
        simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_range, Nat.lt_succ_iff]
      have hterm (d : ℕ) :
          0 ≤ (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) - ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d ∧
          (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) - ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d ≤ ArithmeticFunction.vonMangoldt d := by
        have hv : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
        have hfloor : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := Nat.cast_div_le
        have hlow : (n : ℝ) / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) + 1 := by
          by_cases hd : d = 0
          · simp [hd]
          · have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
            apply (div_le_iff₀ hdp).2
            have hmod : ((n % d : ℕ) : ℝ) < (d : ℝ) := by
              exact_mod_cast Nat.mod_lt _ (Nat.pos_of_ne_zero hd)
            have heq : (n : ℝ) = ((n / d : ℕ) : ℝ) * d + ((n % d : ℕ) : ℝ) := by
              calc
                (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) := by
                  exact_mod_cast (Nat.div_add_mod n d).symm
                _ = _ := by ring
            linarith
        constructor
        · nlinarith [mul_le_mul_of_nonneg_right hfloor hv, show
              (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) = ((n : ℝ) / d) * ArithmeticFunction.vonMangoldt d by ring]
        · nlinarith [mul_le_mul_of_nonneg_right hlow hv, show
              (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) = ((n : ℝ) / d) * ArithmeticFunction.vonMangoldt d by ring]
      have hsub : (n : ℝ) * A - B =
          ∑ d ∈ Finset.range (n + 1), ((n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) - ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d) := by
        simp only [A,B,Finset.mul_sum,Finset.sum_sub_distrib]
      have hv0 : 0 ≤ (n : ℝ) * A - B := by
        rw [hsub]
        exact Finset.sum_nonneg (fun i _ => (hterm i).1)
      have hv1 : (n : ℝ) * A - B ≤ (Real.log 4 + 4) * n := by
        rw [hsub]
        refine (Finset.sum_le_sum (fun i _ => (hterm i).2)).trans ?_
        rw [hsum]
        exact Chebyshev.psi_le_const_mul_self hnp.le
      have hb1 : B ≤ (n : ℝ) * Real.log n := by
        rw [hB, ← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
      have hp : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith [Real.two_le_pi])
      have hb0 : (n : ℝ) * Real.log n - n ≤ B := by
        rw [hB]
        linarith [Stirling.le_log_factorial_stirling (show n ≠ 0 by omega)]
      change |A - Real.log n| ≤ Real.log 4 + 5
      apply abs_le.mpr
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      refine ⟨?_,?_⟩
      · apply (le_of_mul_le_mul_left ?_ hnp)
        calc
          (n : ℝ) * -(Real.log 4 + 5) ≤ -(n : ℝ) := by nlinarith
          _ ≤ (n : ℝ) * (A - Real.log n) := by linarith
      · apply (le_of_mul_le_mul_left ?_ hnp)
        nlinarith
    classical
    let E : ℕ → ℝ := fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / n
    have hnz (n : ℕ) : (n : ZMod 1) = 0 := Subsingleton.elim _ _
    have he : Summable E := by
      simpa only [E, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
        Set.mem_setOf_eq, hnz, if_true] using
          ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    have hE (d : ℕ) : 0 ≤ E d := by
      unfold E
      split <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := d)]
    let C := ∑' n, E n
    have splitSum (x : ℝ) :
        (∑ d ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
          sumPrimeLogDiv x + ∑ d ∈ Finset.range (⌊x⌋₊ + 1), E d := by
      unfold sumPrimeLogDiv
      rw [Nat.primesLE_eq_filter_range, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.Prime
      · simp [E, hd, ArithmeticFunction.vonMangoldt_apply_prime hd]
      · simp [E, hd]
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 6 + C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    let n := ⌊x⌋₊
    have hn : 1 ≤ n := (Nat.le_floor_iff (zero_le_one.trans hx)).2 (by simpa using hx)
    have hxp : 0 < x := lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hx
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hnp : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
    have hlog0 : 0 ≤ Real.log x - Real.log (n : ℝ) := by
      exact sub_nonneg.mpr (Real.log_le_log hnp (Nat.floor_le (zero_le_one.trans hx)))
    have hlog1 : Real.log x - Real.log (n : ℝ) ≤ 1 := by
      have hdiv : x / (n : ℝ) - 1 ≤ 1 := by
        apply sub_le_iff_le_add.mpr
        apply (div_le_iff₀ hnp).mpr
        have hnx : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
        linarith
      rw [← Real.log_div hxp.ne' hnp.ne']
      exact (Real.log_le_sub_one_of_pos (_root_.div_pos hxp hnp)).trans hdiv
    have hsum : 0 ≤ ∑ d ∈ Finset.range (n + 1), E d :=
      Finset.sum_nonneg fun d _ => hE d
    have hC : (∑ d ∈ Finset.range (n + 1), E d) ≤ C :=
      he.sum_le_tsum _ (fun d _ => hE d)
    have hm := abs_le.mp (r9_weighted_bound n hn)
    rw [show n = ⌊x⌋₊ from rfl, splitSum x] at hm
    simp only [Real.norm_eq_abs, norm_one, mul_one]
    apply abs_le.mpr
    constructor <;> linarith [hm.1,hm.2]

end Nat
