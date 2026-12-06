/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_1_LeastPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_2_1_PolynomialBound
public import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_2_1_PolynomialBound

/-!
# Running-time bound for the least good prime (Shoup, Theorem 21.2)

For integers `n > 1` and `m ≥ 1`, Shoup, Theorem 21.2 (numbered Theorem 21.3.1 here) bounds the
least prime `r` such that `r ∤ n` and the multiplicative order of `[n]_r ∈ (ZMod r)ˣ` is greater
than `m`. The source writes the estimate as `r = O(m² · len(n))` with `len(n) = Nat.size n`; its
proof (via Chebyshev's lower bound `∑_{q ≤ x} log q ≥ c x` on the logarithm of the primorial)
actually yields `∑_{q ≤ x} log q ≤ (log n) · (1 + m(m+1)/2)`. Since `log n ≤ len n · log 2`, this
gives the bound `x ≤ c⁻¹ (log n)(1 + m(m+1)/2)`, i.e. `r ≤ A · len(n) · (m + 1)²` for an absolute
constant `A > 0`.

The "good prime" condition and the choice of the least good prime are owned by
`AKS.IsAdmissiblePrime` and `AKS.leastPrime` (with `leastPrime_spec`, `leastPrime_le`,
`leastPrime_iff`) in `Ch21.Theorem_21_3_1_LeastPrime`. The main entry below states the source's
upper bound for that selector as an explicit inequality with an explicit constant, and the
companion derives the running-time reading "`n ↦ leastPrime n m` is bounded by a polynomial in
`len(n)`" for fixed `m`, via `AKS.IsPolynomialInLen` of
`Ch21.Definition_21_2_1_PolynomialBound`.
-/

public section

namespace AKS

/-- Theorem 21.3.1 (Shoup, Theorem 21.2): for integers `n > 1` and `m ≥ 1`, the least prime `r`
such that `r ∤ n` and the multiplicative order of `[n]_r ∈ (ZMod r)ˣ` is greater than `m` — the
value `leastPrime n m` — is `O(m² · len n)`, where `len n = Nat.size n`. The explicit form is
`leastPrime n m ≤ C + C * Nat.size n * (m + 1) ^ 2`, with one absolute constant `C` independent
of `n` and `m`; the constant summand covers the finite initial values `1 ≤ m` with `(m + 1) ^ 2 ≤ C`,
while for larger `m` the source's `(log n)(1 + m(m+1)/2)` is absorbed into
`Nat.size n · (m + 1) ^ 2`. -/
theorem leastPrime_le_mul_size_sq :
    ∃ C : ℕ, ∀ n m : ℕ, 1 < n → 1 ≤ m →
      leastPrime n m ≤ C + C * Nat.size n * (m + 1) ^ 2 :=
  by
    classical
    have lower : ∃ N : ℕ, ∀ R : ℕ, N ≤ R → (R : ℝ) * Real.log 2 / 2 ≤
        Chebyshev.theta (R : ℝ) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (show 0 < Real.log 2 / 16 by positivity))
      obtain ⟨N,hN⟩ := exists_nat_ge (max T 8)
      refine ⟨N, fun R hR ↦ ?_⟩
      have hR' : (N : ℝ) ≤ R := by exact_mod_cast hR
      have h8 : (8 : ℝ) ≤ R := (le_max_right T _).trans (hN.trans hR')
      have hx : (1 : ℝ) ≤ R := by linarith
      have hs : 1 ≤ √(R : ℝ) := by simpa using Real.sqrt_le_sqrt hx
      have hsq : √(R : ℝ)^2 = R := Real.sq_sqrt (by positivity)
      have hsle : √(R : ℝ) ≤ R := by nlinarith
      have hh := hT (R : ℝ) ((le_max_left T 8).trans (hN.trans hR'))
      rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.log_nonneg hx)] at hh
      have hl : Real.log ((R : ℝ) + 1) ≤ Real.log 2 + Real.log (R : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        apply Real.log_le_log (by positivity)
        linarith
      have hm := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (R : ℝ))
      have hm' := mul_le_mul_of_nonneg_left hsle hlog2.le
      have hm8 := mul_le_mul_of_nonneg_right h8 hlog2.le
      have htheta := Chebyshev.theta_ge R
      nlinarith
    obtain ⟨N, hN⟩ := lower
    let C := max N 3
    refine ⟨C, fun n m hn hm ↦ ?_⟩
    let R := C + C * Nat.size n * (m+1)^2
    have hR1 : N ≤ R := (le_max_left N 3).trans (Nat.le_add_right _ _)
    have hR2 : 3 * (Nat.size n * (m+1)^2) ≤ R := by
      calc
        _ ≤ C * (Nat.size n * (m+1)^2) :=
          Nat.mul_le_mul_right _ (le_max_right N 3)
        _ = C * Nat.size n * (m+1)^2 := (Nat.mul_assoc _ _ _).symm
        _ ≤ R := Nat.le_add_left _ _
    have witness : ∃ q ≤ R, q.Prime ∧ ¬ q ∣ n * ∏ j ∈ Finset.range m, (n^(j+1)-1) := by
      classical
      let P := n * (∏ j ∈ Finset.range m, (n^(j+1)-1))
      have hnpos : 0 < n := by omega
      have hPpos : 0 < P := by
        apply Nat.mul_pos hnpos
        apply Finset.prod_pos
        intro j hj
        have hjpos : 1 ≤ j+1 := by omega
        exact Nat.sub_pos_of_lt (hn.trans_le (by simpa only [pow_one] using Nat.pow_le_pow_right hnpos hjpos))
      by_contra! hbad
      have hpdiv : primorial R ∣ P := by
        rw [primorial_eq_prod_primesLE]
        apply Finset.prod_primes_dvd P
        · intro q hq
          exact (Nat.prime_of_mem_primesLE hq).prime
        · intro q hq
          exact hbad q (Nat.le_of_mem_primesLE hq) (Nat.prime_of_mem_primesLE hq)
      have hPlt : P ≤ n ^ (m+1)^2 := by
        have hprod : (∏ j ∈ Finset.range m, (n^(j+1)-1)) ≤ (∏ _ ∈ Finset.range m, n^m) := by
          apply Finset.prod_le_prod'
          intro j hj
          have hj' : j+1 ≤ m := by
            have := Finset.mem_range.mp hj
            omega
          exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right hnpos hj')
        rw [Finset.prod_const, Finset.card_range, ← pow_mul] at hprod
        calc
          P ≤ n * n^(m*m) := Nat.mul_le_mul_left n hprod
          _ = n^(1+m*m) := by rw [pow_add, pow_one]
          _ ≤ n^((m+1)^2) := Nat.pow_le_pow_right hnpos (by nlinarith)
      have htheta := (hN R hR1).trans
        (show Chebyshev.theta (R : ℝ) ≤ ((m+1)^2 : ℕ) * Real.log (n : ℝ) from by
          rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
          have hp : (primorial R : ℝ) ≤ (n : ℝ) ^ ((m+1)^2 : ℕ) := by
            exact_mod_cast (Nat.le_of_dvd hPpos hpdiv).trans hPlt
          have hl := Real.log_le_log (show (0 : ℝ) < primorial R by exact_mod_cast primorial_pos R) hp
          simpa only [Real.log_pow] using hl)
      have hlog := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast hnpos)
        (show (n : ℝ) ≤ (2 : ℝ)^(Nat.size n) by exact_mod_cast (Nat.lt_size_self n).le)
      rw [Real.log_pow] at hlog
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsize : (0:ℝ) < Nat.size n := by exact_mod_cast Nat.size_pos.mpr hnpos
      have hb : (0:ℝ) < ((m+1)^2 : ℕ) := by positivity
      have hR2' : 3 * ((Nat.size n : ℝ) * (((m+1)^2 : ℕ) : ℝ)) ≤ R := by
        exact_mod_cast hR2
      have h2 := mul_le_mul_of_nonneg_right hR2' hlog2.le
      have h3 := mul_le_mul_of_nonneg_left hlog hb.le
      have h4 := mul_pos hsize (mul_pos hb hlog2)
      exact (not_lt_of_ge (htheta.trans h3)) (by nlinarith)
    have good (q : ℕ) (hq : q.Prime)
        (hd : ¬ q ∣ n * ∏ j ∈ Finset.range m, (n^(j+1)-1)) :
        ¬ q ∣ n ∧ ∃ h : n.Coprime q, m < orderOf (ZMod.unitOfCoprime n h) := by
      have hnd : ¬ q ∣ n := fun h ↦ hd (dvd_mul_of_dvd_left h _)
      have hcop : n.Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
      refine ⟨hnd,hcop,?_⟩
      haveI : NeZero q := ⟨hq.ne_zero⟩
      let u := ZMod.unitOfCoprime n hcop
      let k := orderOf u
      change m < k
      by_contra! hk
      have hkpos : 0 < k := orderOf_pos u
      have hv : ((n : ZMod q)^k) = 1 := by
        have hh := congrArg (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) (pow_orderOf_eq_one u)
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, k, ZMod.coe_unitOfCoprime] using hh
      have hnpos : 0 < n := by omega
      have hn1 : 1 ≤ n^k := Nat.one_le_pow _ _ (by omega)
      have hqd : q ∣ n^k-1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub hn1, Nat.cast_pow, Nat.cast_one, hv, sub_self]
      apply hd
      apply dvd_mul_of_dvd_right
      have hmem : k-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have heq : k-1+1 = k := by omega
      have hprod := Finset.dvd_prod_of_mem (fun j ↦ n^(j+1)-1) hmem
      change n^(k-1+1)-1 ∣ _ at hprod
      rw [heq] at hprod
      exact hqd.trans hprod
    obtain ⟨q,hq,hprime,hnq⟩ := witness
    exact ((leastPrime_spec n m hn hm).2 q
      ((isAdmissiblePrime_iff n m q).2 ⟨hprime,good q hprime hnq⟩)).trans hq

/-- Helper for the bound of Theorem 21.3.1: there is an absolute constant `C` such that for all
`n > 1` and `m ≥ 1` some good prime `r` (`r.Prime`, `r ∤ n`, and
`m < orderOf (ZMod.unitOfCoprime n h)` for the coprimality witness `h`, packaged as
`IsAdmissiblePrime n m r`) satisfies `r ≤ C + C * len n * (m + 1) ^ 2`, where `len n = Nat.size n`.
This transports the source's `O(m² · len n)` estimate onto the witness used in the running-time
argument. -/
theorem exists_lePrime_le_mul_size_sq :
    ∃ C : ℕ, ∀ n m : ℕ, 1 < n → 1 ≤ m →
      ∃ r : ℕ, IsAdmissiblePrime n m r ∧ r ≤ C + C * Nat.size n * (m + 1) ^ 2 :=
  by
    obtain ⟨C, hC⟩ := leastPrime_le_mul_size_sq
    refine ⟨C, fun n m hn hm ↦ ⟨leastPrime n m, (leastPrime_spec n m hn hm).1, hC n m hn hm⟩⟩

/-- Polynomial companion of Theorem 21.3.1: for fixed `m ≥ 1` the size function
`n ↦ leastPrime n m` is bounded by a polynomial in `len n`. This is the form consumed by the
running-time analysis of Algorithm AKS (`AKS.IsPolynomialInLen`). -/
theorem leastPrime_isPolynomialInLen (m : ℕ) (hm : 1 ≤ m) :
    IsPolynomialInLen fun n ↦ leastPrime n m :=
  by
    obtain ⟨C, hC⟩ := leastPrime_le_mul_size_sq
    refine ⟨1, ((C + C * (m+1)^2 : ℕ) : ℝ), fun n hn ↦ ?_⟩
    have hs := Nat.size_pos.mpr (show 0<n by omega)
    have h : leastPrime n m ≤ (C + C*(m+1)^2) * Nat.size n := by
      calc
        _ ≤ C + C * Nat.size n * (m+1)^2 := hC n m hn hm
        _ ≤ C * Nat.size n + C * Nat.size n * (m+1)^2 :=
          Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left C hs)
            (C * Nat.size n * (m+1)^2)
        _ = _ := by ring
    simpa only [pow_one, Nat.cast_mul] using (show ((leastPrime n m : ℕ) : ℝ) ≤
      (((C + C*(m+1)^2) * Nat.size n : ℕ) : ℝ) by exact_mod_cast h)

end AKS

/- Non-source-facing signature checks of the reused owners and polynomial-bound vocabulary.
#check @AKS.leastPrime
#check @AKS.IsAdmissiblePrime
#check @AKS.leastPrime_spec
#check @AKS.IsPolynomialInLen
#check @Nat.size -/

end
