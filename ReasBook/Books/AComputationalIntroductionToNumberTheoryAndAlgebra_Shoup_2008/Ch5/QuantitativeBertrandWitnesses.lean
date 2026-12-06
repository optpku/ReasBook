/-
Authors: Yankun Wang
-/

module
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_2_1_Pi

/-!
# Small-argument certificates for quantitative Bertrand

For `4 ≤ m < 4096`, place `m` in one of the forty dyadic subintervals.
Every prime in `(upper, 2 * lower]` for its subinterval belongs to `(m, 2 * m]`.
The lower bound for the logarithm follows from the left endpoint's power of two.
Lean checks the range, primality, and distinctness of each finite witness list.
-/

namespace Nat
/-- The primes strictly above `lo` and at most `hi`. -/
private def checkedPrimes (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ioc lo hi).filter Nat.Prime

private theorem mem_checkedPrimes {lo hi p : ℕ} :
    p ∈ checkedPrimes lo hi ↔ lo < p ∧ p ≤ hi ∧ p.Prime := by
  simp only [checkedPrimes, Finset.mem_filter, Finset.mem_Ioc]
  tauto

private def blockLo (k j : ℕ) : ℕ := (4 + j) * 2 ^ k
private def blockHi (k j : ℕ) : ℕ := (5 + j) * 2 ^ k - 1

private def bertrandWitnesses : ℕ → ℕ → List ℕ
  | 0, 0 => [5]
  | 0, 1 => [7]
  | 0, 2 => [7, 11]
  | 0, 3 => [11, 13]
  | 1, 0 => [11, 13]
  | 1, 1 => [13, 17]
  | 1, 2 => [17, 19]
  | 1, 3 => [17, 19]
  | 2, 0 => [23, 29]
  | 2, 1 => [29, 31, 37]
  | 2, 2 => [29, 31, 37]
  | 2, 3 => [37, 41, 43, 47]
  | 3, 0 => [41, 43, 47, 53]
  | 3, 1 => [53, 59, 61, 67]
  | 3, 2 => [59, 61, 67, 71, 73]
  | 3, 3 => [67, 71, 73, 79, 83, 89]
  | 4, 0 => [83, 89, 97, 101, 103, 107]
  | 4, 1 => [97, 101, 103, 107, 109, 113, 127]
  | 4, 2 => [113, 127, 131, 137, 139, 149, 151, 157]
  | 4, 3 => [131, 137, 139, 149, 151, 157, 163, 167, 173, 179]
  | 5, 0 => [163, 167, 173, 179, 181, 191, 193, 197, 199, 211]
  | 5, 1 => [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]
  | 5, 2 => [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
  | 5, 3 => [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
        349]
  | 6, 0 => [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
        421, 431, 433]
  | 6, 1 => [389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
        479, 487, 491, 499, 503, 509, 521]
  | 6, 2 => [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
        557, 563, 569, 571, 577, 587, 593, 599, 601, 607]
  | 6, 3 => [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
        617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]
  | 7, 0 => [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
        739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
        839, 853]
  | 7, 1 => [769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
        877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
        983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033]
  | 7, 2 => [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
        1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
        1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
        1193, 1201, 1213, 1217]
  | 7, 3 => [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
        1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
        1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
        1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423]
  | 8, 0 => [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
        1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471,
        1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559,
        1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637,
        1657, 1663, 1667, 1669, 1693, 1697, 1699]
  | 8, 1 => [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
        1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721,
        1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823,
        1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
        1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027,
        2029, 2039, 2053, 2063, 2069]
  | 8, 2 => [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901,
        1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
        2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099,
        2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
        2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309,
        2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393,
        2399, 2411, 2417, 2423]
  | 8, 3 => [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
        2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
        2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
        2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
        2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551,
        2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671,
        2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
        2749, 2753, 2767]
  | 9, 0 => [2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677,
        2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
        2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
        2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963,
        2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
        3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203,
        3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313,
        3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407,
        3413, 3433, 3449]
  | 9, 1 => [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191,
        3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
        3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391,
        3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517,
        3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
        3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701,
        3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
        3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919,
        3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021,
        4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127]
  | 9, 2 => [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691,
        3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
        3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911,
        3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013,
        4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127,
        4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
        4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339,
        4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457,
        4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567,
        4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673,
        4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793,
        4799, 4801, 4813, 4817, 4831, 4861, 4871]
  | 9, 3 => [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217,
        4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297,
        4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441,
        4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547,
        4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651,
        4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783,
        4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903,
        4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993,
        4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099,
        5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227,
        5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347,
        5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
        5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557,
        5563, 5569]
  | _, _ => []

set_option maxHeartbeats 20000000 in
-- Primality proofs for all forty witness lists are elaborated in this declaration.
set_option maxRecDepth 12000 in
private theorem dyadic_bertrand_certificate (k : Fin 10) (j : Fin 4) :
    blockHi k j < 2 * (k.val + 3) * (checkedPrimes (blockHi k j) (2 * blockLo k j)).card := by
  have hn : (bertrandWitnesses k j).Nodup := by
    fin_cases k <;> fin_cases j <;> decide +kernel
  have hl : blockHi k j < 2 * (k.val + 3) * (bertrandWitnesses k j).length := by
    fin_cases k <;> fin_cases j <;> decide +kernel
  have hp : ∀ p ∈ bertrandWitnesses k j, blockHi k j < p ∧ p ≤ 2 * blockLo k j ∧ p.Prime := by
    fin_cases k <;> fin_cases j <;>
      norm_num [bertrandWitnesses, blockHi, blockLo, List.forall_mem_cons]
  have hs : (bertrandWitnesses k j).toFinset ⊆ checkedPrimes (blockHi k j) (2 * blockLo k j) := by
    intro p h
    exact mem_checkedPrimes.mpr (hp p (List.mem_toFinset.mp h))
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn] at hc
  exact hl.trans_le (Nat.mul_le_mul_left _ hc)

private def tinyL (m : ℕ) : ℕ := if m = 1 then 1 else 2

private theorem three_small_bertrand_cases :
    ∀ m : Fin 4, 0 < m.val →
      2 ^ tinyL m.val ≤ 2 * m.val ∧
        m.val < 2 * tinyL m.val * (checkedPrimes m.val (2 * m.val)).card := by decide +kernel

private theorem bertrand_of_dyadic_bound (m L : ℕ) (hm : 0 < m)
    (hL : 2 ^ L ≤ 2 * m) (h : m < 2 * L * (primesBetween m).card) :
    (m : ℝ) / (3 * Real.log (2 * m)) < (primeCountBetween m : ℝ) := by
  have hLn : (L : ℝ) * Real.log 2 ≤ Real.log (2 * m) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by norm_num) _) (by exact_mod_cast hL)
  have hScale : 2 * (L : ℝ) ≤ 3 * Real.log (2 * m) := by
    have hLogTwo : (2 : ℝ) ≤ 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hMul := mul_le_mul_of_nonneg_right hLogTwo (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    linarith
  have h2 : (m : ℝ) < 2 * (L : ℝ) * ((primesBetween m).card : ℝ) := by exact_mod_cast h
  have hp : 1 < (2 : ℝ) * m := by exact_mod_cast (by omega : 1 < 2 * m)
  rw [primeCountBetween_eq_card_primesBetween]
  apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) (Real.log_pos hp))).mpr
  calc
    _ < 2 * (L : ℝ) * ((primesBetween m).card : ℝ) := h2
    _ = ((primesBetween m).card : ℝ) * (2 * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale (Nat.cast_nonneg _)

/-- Verified treatment of the small range for Shoup's quantitative Bertrand bound. -/
public theorem bertrand_primeCountBetween_small (m : ℕ) (hm : 0 < m) (hm' : m < 4096) :
    (m : ℝ) / (3 * Real.log (2 * m)) < (primeCountBetween m : ℝ) := by
  by_cases hm4 : m < 4
  · obtain ⟨hPower, hCount⟩ := three_small_bertrand_cases ⟨m, hm4⟩ hm
    have hEq : checkedPrimes m (2 * m) = primesBetween m := by
      ext p
      rw [mem_checkedPrimes, mem_primesBetween]
    rw [hEq] at hCount
    exact bertrand_of_dyadic_bound m (tinyL m) hm hPower hCount
  · let k := Nat.log 2 m - 2
    have hkEq : k + 2 = Nat.log 2 m := Nat.sub_add_cancel
      (Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) (by omega : 2 ^ 2 ≤ m))
    have hk : k < 10 := by
      have h := Nat.log_lt_of_lt_pow hm.ne' (show m < 2 ^ 12 from hm')
      omega
    have hℓ : 4 * 2 ^ k ≤ m := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, add_comm 2, hkEq]
      exact Nat.pow_log_le_self 2 hm.ne'
    have hu : m < 8 * 2 ^ k := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, add_comm 3,
        show k + 3 = (Nat.log 2 m).succ by omega]
      exact Nat.lt_pow_succ_log_self (by decide) m
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    let j := m / 2 ^ k - 4
    have hjLow : 4 ≤ m / 2 ^ k := (Nat.le_div_iff_mul_le hp).mpr hℓ
    have hj : j < 4 := by
      have h := (Nat.div_lt_iff_lt_mul hp).mpr hu
      omega
    have hjEq : 4 + j = m / 2 ^ k := by omega
    have hlo : blockLo k j ≤ m := by
      rw [blockLo, hjEq]
      exact Nat.div_mul_le_self _ _
    have hhi : m ≤ blockHi k j := by
      have h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (m / 2 ^ k))
      rw [← hjEq, show (4 + j).succ = 5 + j by omega] at h
      unfold blockHi
      omega
    have hPow : 2 ^ (k + 3) ≤ 2 * m := by
      rw [pow_add]
      omega
    have hcert := dyadic_bertrand_certificate ⟨k, hk⟩ ⟨j, hj⟩
    change blockHi k j < 2 * (k + 3) * (checkedPrimes (blockHi k j) (2 * blockLo k j)).card at hcert
    have hcard : (checkedPrimes (blockHi k j) (2 * blockLo k j)).card ≤ (primesBetween m).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hp1, hp2, hpr⟩ := mem_checkedPrimes.mp hp
      exact mem_primesBetween.mpr ⟨hhi.trans_lt hp1, by omega, hpr⟩
    exact bertrand_of_dyadic_bound m (k + 3) hm hPow
      (hhi.trans_lt (hcert.trans_le (Nat.mul_le_mul_left _ hcard)))

end Nat
