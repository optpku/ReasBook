/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_3_2_PrimeProduct
public import Mathlib.NumberTheory.PrimeCounting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Theorem 10.3.2 (Shoup, Theorem 10.5): the rough-count approximation

For all real `x ≥ 0` and `y ≥ 0`, the number `R(x, y)` of `y`-rough positive integers up to `x`
satisfies `|R(x, y) - x · ∏_{p ≤ y} (1 - 1/p)| ≤ 2^{π(y)}`.
-/

@[expose] public section

namespace Ch10

/-- Theorem 10.3.2 (Shoup, Theorem 10.5): for real `x ≥ 0` and `y ≥ 0`,
`|R(x, y) - x · ∏_{p ≤ y} (1 - 1/p)| ≤ 2^{π(y)}`, where `R` is `Ch10.roughNumberCountReal`,
the product is `Ch10.primeProduct y`, and `π(y)` is `Nat.primeCounting ⌊y⌋₊`. -/
theorem roughNumberCountReal_sub_mul_primeProduct_abs_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(roughNumberCountReal x y : ℝ) - x * primeProduct y| ≤
      (2 : ℝ) ^ (Nat.primeCounting ⌊y⌋₊) :=
  by
    classical
    let P := (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)
    let N := ⌊x⌋₊
    let I := Finset.Icc 1 N
    let d (s : Finset ℕ) := ∏ p ∈ s, p
    let sg (s : Finset ℕ) : ℝ := (-1) ^ s.card
    let f (n p : ℕ) : ℝ := if p ∣ n then 1 else 0
    have prime_mem {p : ℕ} (hp : p ∈ P) : p.Prime :=
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hd {s : Finset ℕ} (hs : s ⊆ P) : 0 < d s := by
      apply Finset.prod_pos
      intro p hp
      exact (prime_mem (hs hp)).pos
    have hdvd {s : Finset ℕ} (hs : s ⊆ P) (n : ℕ) :
        d s ∣ n ↔ ∀ p ∈ s, p ∣ n := by
      constructor
      · intro h p hp
        exact (Finset.dvd_prod_of_mem id hp).trans h
      · intro h
        apply Finset.prod_dvd_of_isRelPrime
        · intro a ha b hb hab
          apply Nat.coprime_iff_isRelPrime.mp
          exact (prime_mem (hs ha)).coprime_iff_not_dvd.mpr (fun hdiv => hab ((Nat.prime_dvd_prime_iff_eq (prime_mem (hs ha)) (prime_mem (hs hb))).mp hdiv))
        · exact h
    have hcount (a : ℕ) (ha : 0 < a) :
        (I.filter (fun n => a ∣ n)).card = N / a := by
      rw [← show (Finset.Icc 1 (N/a)).card = N/a by simp]
      symm
      apply Finset.card_bij (fun j _ => a * j)
      · intro j hj
        obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩, dvd_mul_right _ _⟩
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' (by omega))
        · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hj2
      · intro j hj k hk heq
        exact Nat.eq_of_mul_eq_mul_left ha heq
      · intro n hn
        obtain ⟨hnI,⟨j,rfl⟩⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hnI
        refine ⟨j,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
        · by_contra h
          have hj : j = 0 := by omega
          simp [hj] at h1
        · exact (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using h2)
    have hprod {s : Finset ℕ} (hs : s ⊆ P) (n : ℕ) :
        (∏ p ∈ s, f n p) = if d s ∣ n then 1 else 0 := by
      by_cases h : d s ∣ n
      · rw [if_pos h]
        exact Finset.prod_eq_one (fun p hp => if_pos ((hdvd hs n).mp h p hp))
      · rw [if_neg h]
        have hh : ¬ (∀ p ∈ s, p ∣ n) := fun h' => h ((hdvd hs n).mpr h')
        push_neg at hh
        obtain ⟨p,hp,hpn⟩ := hh
        exact Finset.prod_eq_zero hp (if_neg hpn)
    have hproduct n : (∏ p ∈ P, (1 - f n p)) =
        if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0 := by
      by_cases h : ∀ p ∈ P, ¬ p ∣ n
      · rw [if_pos h]
        apply Finset.prod_eq_one
        intro p hp
        simp [f,h p hp]
      · rw [if_neg h]
        push_neg at h
        obtain ⟨p,hp,hpn⟩ := h
        exact Finset.prod_eq_zero hp (by simp [f,hpn])
    have hrough (n : ℕ) (hn : n ∈ I) :
        IsRoughReal y n ↔ ∀ p ∈ P, ¬ p ∣ n := by
      change n ≠ 0 ∧ _ ↔ _
      constructor
      · intro h p hp
        exact h.2 p (Finset.mem_filter.mp hp).1 (prime_mem hp) (Finset.mem_filter.mp hp).2
      · intro h
        have hn0 : n ≠ 0 := by
          have := (Finset.mem_Icc.mp hn).1
          omega
        exact ⟨hn0, fun p hp _ hpy => h p (Finset.mem_filter.mpr ⟨hp,hpy⟩)⟩
    have hsum (n : ℕ) : (∏ p ∈ P, (1 - f n p)) =
        ∑ s ∈ P.powerset, sg s * (if d s ∣ n then 1 else 0) := by
      rw [Finset.prod_sub (fun _ => (1 : ℝ)) (f n)]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.prod_const_one, mul_one, hprod (Finset.mem_powerset.mp hs)]
    have hR : (roughNumberCountReal x y : ℝ) = ∑ s ∈ P.powerset, sg s * (N / d s : ℕ) := by
      calc
        _ = ∑ n ∈ I, (if IsRoughReal y n then (1 : ℝ) else 0) := by
          unfold roughNumberCountReal
          rw [← Finset.sum_filter]
          simp [I,N]
        _ = ∑ n ∈ I, ∏ p ∈ P, (1 - f n p) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [hproduct]
          by_cases h : IsRoughReal y n
          · rw [if_pos h, if_pos ((hrough n hn).mp h)]
          · rw [if_neg h]
            symm
            apply if_neg
            intro q
            exact h ((hrough n hn).mpr q)
        _ = ∑ s ∈ P.powerset, sg s * (N / d s : ℕ) := by
          simp only [hsum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s hs
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            hcount _ (hd (Finset.mem_powerset.mp hs))]
    have hmain : x * primeProduct y = ∑ s ∈ P.powerset, sg s * (x / (d s : ℝ)) := by
      change x * (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) = _
      rw [Finset.prod_sub (fun _ => (1 : ℝ)) (fun p : ℕ => (p : ℝ)⁻¹), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.prod_const_one, mul_one, div_eq_mul_inv, d, Nat.cast_prod, Finset.prod_inv_distrib, sg]
      ring
    rw [hR,hmain,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ s ∈ P.powerset, |sg s * ↑(N / d s) - sg s * (x / ↑(d s))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ P.powerset, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have hd0 := hd (Finset.mem_powerset.mp hs)
        have hx0 : 0 ≤ x / (d s : ℝ) := by positivity
        rw [← mul_sub, abs_mul]
        have hs1 : |sg s| = 1 := by simp [sg,abs_pow]
        rw [hs1,one_mul]
        change |(⌊x⌋₊ / d s : ℕ) - x / ↑(d s)| ≤ (1 : ℝ)
        rw [← Nat.floor_div_natCast]
        exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (x / (d s : ℝ))],
          by linarith [Nat.floor_le hx0]⟩
      _ = (2 : ℝ) ^ P.card := by simp [Finset.card_powerset, Nat.cast_pow]
      _ ≤ _ := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        have hcard : P.card ≤ (Nat.primesLE ⌊y⌋₊).card := by
          exact Finset.card_le_card (Finset.filter_subset _ _)
        exact pow_le_pow_right₀ (by norm_num) hcard

/-- View of Theorem 10.3.2 stated with the real-indexed prime count `Nat.primeCountingReal y`,
which is definitionally `Nat.primeCounting ⌊y⌋₊`. -/
theorem roughNumberCountReal_sub_mul_primeProduct_abs_le_primeCountingReal (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(roughNumberCountReal x y : ℝ) - x * primeProduct y| ≤
      (2 : ℝ) ^ (Nat.primeCountingReal y) :=
  by
    exact roughNumberCountReal_sub_mul_primeProduct_abs_le x y hx hy

/-- View of Theorem 10.3.2 with the exponent written as the cardinality of the finite set of
primes at most `y`, `|R(x, y) - x · ∏_{p ≤ y} (1 - 1/p)| ≤ 2^{#(primes ≤ y)}`, under the same
nonnegativity hypotheses as the source. -/
theorem roughNumberCountReal_sub_mul_primeProduct_abs_le_card (x y : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    |(roughNumberCountReal x y : ℝ) - x * primeProduct y| ≤
      (2 : ℝ) ^ (Nat.primesLE ⌊y⌋₊).card :=
  by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact roughNumberCountReal_sub_mul_primeProduct_abs_le x y hx hy

end Ch10
