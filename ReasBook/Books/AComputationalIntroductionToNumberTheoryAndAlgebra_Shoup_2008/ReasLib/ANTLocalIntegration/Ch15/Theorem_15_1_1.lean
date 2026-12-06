/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_2_SmoothCount
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_2_SmoothCount
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Theorem 15.1.1: a lower bound for the smooth-number count

The source's `Ψ(y, x)` is the count of `y`-smooth positive integers up to `x`, i.e. those whose
prime divisors are at most `y`; it is represented by `Ch15.smoothCount ⌊y x⌋₊ ⌊x⌋₊` along the
integer diagonal `⌊x⌋₊` of the real variable `x`, and `Ch15.smoothCount_eq_smoothFactorCount_succ`
relates it to the strict-bound count `Ch15.smoothFactorCount`. The source's `o(1)` term is produced
by the theorem as an error family `δ` with `δ =o[atTop] 1`, not assumed as an arbitrary input.
-/

public section

open Asymptotics Filter

namespace Ch15

/-- Theorem 15.1.1. Let `y` be a function of `x` with `y x / log x → ∞` and
`u = log x / log (y x) → ∞` as `x → ∞`. Then there exists an error family `δ =o[atTop] 1` such
that eventually
`x · exp((-1 + δ x) · u · log log x) ≤ Ψ(y x, x)`.

The source count `Ψ(y x, x)` counts integers up to `⌊x⌋₊` whose prime divisors are at most `y x`;
for a natural bound it is `smoothCount ⌊y x⌋₊ ⌊x⌋₊`, equal to the strict-bound count
`smoothFactorCount (⌊y x⌋₊ + 1) ⌊x⌋₊` by `smoothCount_eq_smoothFactorCount_succ`. The bound is
stated along the integer diagonal `⌊x⌋₊` of the real variable `x`, and the smoothness bound is
floored to `⌊y x⌋₊`, matching the existing `Ch15` convention of `smoothDensityEstimate`. -/
theorem smoothCount_lowerBound (y : ℝ → ℝ)
    (hylog : Tendsto (fun x : ℝ ↦ y x / Real.log x) atTop atTop)
    (hu : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (y x)) atTop atTop) :
    ∃ delta : ℝ → ℝ,
      delta =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
        ∀ᶠ x : ℝ in atTop,
          x * Real.exp
              ((-1 + delta x) * (Real.log x / Real.log (y x)) * Real.log (Real.log x))
            ≤ (smoothCount ⌊y x⌋₊ ⌊x⌋₊ : ℝ) :=
  by
    have choose_mul_le_smoothCount_of_disjoint_primes
        {y N v k : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ v < p ∧ p ≤ y)
        (hvy : v ≤ y) (hN : y ^ k * v ≤ N) :
        P.card.choose k * v ≤ smoothCount y N := by
      classical
      let A := (P.powersetCard k).product (Finset.Icc 1 v)
      let B := (Finset.Icc 1 N).filter (fun m ↦ ∀ p ∈ m.primeFactors, p ≤ y)
      let f (a : Finset ℕ × ℕ) := (∏ p ∈ a.1, p) * a.2
      have hsub (a) (ha : a ∈ A) : a.1 ⊆ P :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp ha).1).1
      have hc (a) (ha : a ∈ A) : a.1.card = k :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp ha).1).2
      have hv (a) (ha : a ∈ A) : 1 ≤ a.2 ∧ a.2 ≤ v :=
        Finset.mem_Icc.mp (Finset.mem_product.mp ha).2
      have hpos (a) (ha : a ∈ A) : 0 < ∏ p ∈ a.1, p :=
        Finset.prod_pos (fun p hp ↦ (hP p (hsub a ha hp)).1.pos)
      have hfac (a) (ha : a ∈ A) {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ q ∈ a.1, q) :
          p ∈ a.1 := by
        obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
        obtain he | he := ((hP q (hsub a ha hq)).1.eq_one_or_self_of_dvd p hpq)
        · exact (hp.ne_one he).elim
        · exact he ▸ hq
      have hmem (a) (ha : a ∈ A) : f a ∈ B := by
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_Icc.mpr
          constructor
          · exact Nat.mul_pos (hpos a ha) (hv a ha).1
          · have hprod : (∏ p ∈ a.1, p) ≤ y^k := by
              rw [← hc a ha, ← Finset.prod_const]
              exact Finset.prod_le_prod' (fun p hp ↦ (hP p (hsub a ha hp)).2.2)
            exact (Nat.mul_le_mul hprod (hv a ha).2).trans hN
        · intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          obtain hm | hm := hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)
          · exact (hP p (hsub a ha (hfac a ha hpr hm))).2.2
          · exact ((Nat.le_of_dvd (hv a ha).1 hm).trans (hv a ha).2).trans hvy
      have hinj : Set.InjOn f (A : Set (Finset ℕ × ℕ)) := by
        have hto (a b : Finset ℕ × ℕ) (ha : a ∈ A) (hb : b ∈ A)
            (hab : f a = f b) : a.1 ⊆ b.1 := by
          intro p hp
          have h := hP p (hsub a ha hp)
          have hf : p ∣ f b := hab ▸ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) a.2
          obtain hm | hm := h.1.dvd_mul.mp hf
          · exact hfac b hb h.1 hm
          · exact ((Nat.le_of_dvd (hv b hb).1 hm).trans (hv b hb).2).not_gt h.2.1 |>.elim
        intro a ha b hb hab
        have hs : a.1 = b.1 := Finset.Subset.antisymm (hto a b ha hb hab) (hto b a hb ha hab.symm)
        have hprod : (∏ p ∈ a.1, p) * a.2 = (∏ p ∈ a.1, p) * b.2 := by
          simpa only [f, hs] using hab
        exact Prod.ext hs (Nat.mul_left_cancel (hpos a ha) hprod)
      have hmain := Finset.card_le_card_of_injOn f hmem hinj
      rw [show A.card = P.card.choose k * v by simp [A, Nat.card_Icc]] at hmain
      exact hmain
    have eventually_card_prime_band_lower :
        ∀ᶠ Y : ℝ in atTop,
          Real.log 2 / 4 * Y / Real.log Y ≤
            (((⌊Y⌋₊ : ℕ).primesLE \ (⌊Y / 8⌋₊ : ℕ).primesLE).card : ℝ) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      obtain ⟨T, hT⟩ := eventually_atTop.mp
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
          (show 0 < Real.log 2 / 16 by positivity))
      refine eventually_atTop.mpr ⟨max T 8, fun Y hY ↦ ?_⟩
      have h8 : 8 ≤ Y := (le_max_right T _).trans hY
      have h1 : 1 ≤ Y := by linarith
      have hL : 0 < Real.log Y := Real.log_pos (by linarith)
      have hs : 1 ≤ √Y := by simpa using Real.sqrt_le_sqrt h1
      have hsq : √Y ^ 2 = Y := Real.sq_sqrt (by positivity)
      have hsle : √Y ≤ Y := by nlinarith
      have hh := hT Y ((le_max_left _ _).trans hY)
      rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hL.le] at hh
      have hl : Real.log (Y + 2) ≤ Real.log 2 + Real.log Y := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        apply Real.log_le_log (by positivity)
        linarith
      have hθ : Y * Real.log 2 / 2 ≤ Chebyshev.theta Y := by
        have hm := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg Y)
        have hm' := mul_le_mul_of_nonneg_left hsle hlog2.le
        have hm8 := mul_le_mul_of_nonneg_right h8 hlog2.le
        have hθ := Chebyshev.theta_ge' h1
        nlinarith
      have hlog4 : Real.log 4 = 2*Real.log 2 := by
        rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num), two_mul]
      have hθ' : Chebyshev.theta (Y/8) ≤ (Y/4)*Real.log 2 := by
        have a := Chebyshev.theta_le_log4_mul_x (show 0 ≤ Y/8 by positivity)
        rw [hlog4] at a
        linarith
      let A := (⌊Y⌋₊ : ℕ).primesLE
      let B := (⌊Y/8⌋₊ : ℕ).primesLE
      have hBA : B ⊆ A := Nat.primesLE_mono (Nat.floor_mono (by linarith))
      have hsums := Finset.sum_sdiff (f := fun p : ℕ ↦ Real.log p) hBA
      change (∑ p ∈ A \ B, Real.log p) + (∑ p ∈ B, Real.log p) = ∑ p ∈ A, Real.log p at hsums
      have hA : (∑ p ∈ A, Real.log p) = Chebyshev.theta Y := (Chebyshev.theta_eq_sum_primesLE _).symm
      have hB : (∑ p ∈ B, Real.log p) = Chebyshev.theta (Y/8) := (Chebyshev.theta_eq_sum_primesLE _).symm
      rw [hA, hB] at hsums
      have hsum : (∑ p ∈ A \ B, Real.log p) ≤ ((A \ B).card : ℝ) * Real.log Y := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hm := (Finset.mem_sdiff.mp hp).1
        have hp' : (p : ℝ) ≤ Y := (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_mem_primesLE hm)
        exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hm).pos) hp'
      apply (div_le_iff₀ hL).mpr
      change Real.log 2 / 4 * Y ≤ ((A \ B).card : ℝ) * Real.log Y
      linarith

    have half_ratio_pow_le_choose (n k : ℕ) (hk : 0 < k) (hnk : 2*k ≤ n) :
        ((n : ℝ)/(2*k))^k ≤ (n.choose k : ℝ) := by
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      have ha : (n : ℝ)/2 ≤ (n+1-k : ℕ) := by
        have ht : k ≤ n+1 := by omega
        push_cast [Nat.cast_sub ht]
        have hb : 2*(k : ℝ) ≤ n := by exact_mod_cast hnk
        linarith
      have hfac : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
      have hfacPos : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      calc
        _ = ((n : ℝ)/2)^k / (k : ℝ)^k := by rw [← div_pow, div_div]
        _ ≤ ((n+1-k : ℕ) : ℝ)^k / (k : ℝ)^k :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (by positivity)
        _ ≤ ((n+1-k : ℕ) : ℝ)^k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hfacPos hfac
        _ ≤ _ := Nat.pow_le_choose k n
    let c := Real.log 2 / 4
    have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    let D := |Real.log (c / 2)| + |Real.log 16|
    have hY : Tendsto y atTop atTop := by
      refine tendsto_atTop.mpr (fun A ↦ ?_)
      filter_upwards [hylog.eventually_ge_atTop (max A 1),
        Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hA hX
      have hX' : 0 < Real.log x := zero_lt_one.trans_le hX
      have hk := (le_div_iff₀ hX').mp hA
      exact (le_max_left A 1).trans <|
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_right A 1)) hX).trans hk
    have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    refine ⟨fun x ↦ -D / Real.log (Real.log x), (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
    · exact hloglog.const_div_atTop (-D)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hY.eventually_ge_atTop 8,
      hloglog.eventually_ge_atTop 1, hu.eventually_ge_atTop 1,
      hylog.eventually_ge_atTop (2 / c), hY.eventually eventually_card_prime_band_lower] with x hx hY8 hll hu1 hyl hb
    let Y := y x
    let L := Real.log x
    let L₂ := Real.log L
    let G := Real.log Y
    let u := L / G
    let k : ℕ := ⌊u⌋₊
    let f := u - k
    let z := Y ^ f
    let v := max 1 (⌊z / 8⌋₊ : ℕ)
    let P := (⌊Y⌋₊ : ℕ).primesLE \ (⌊Y / 8⌋₊ : ℕ).primesLE
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hYP : 0 < Y := by linarith [show 8 ≤ Y from hY8]
    have hY1 : 1 ≤ Y := by linarith [show 8 ≤ Y from hY8]
    have hG : 0 < G := Real.log_pos (by linarith [show 8 ≤ Y from hY8])
    have hl₂ : 0 < L₂ := zero_lt_one.trans_le hll
    have huP : 0 ≤ u := zero_le_one.trans hu1
    have huG : u * G = L := div_mul_cancel₀ _ hG.ne'
    have hL : 0 < L := huG ▸ mul_pos (zero_lt_one.trans_le hu1) hG
    have hk : (k : ℝ) ≤ u := Nat.floor_le huP
    have hkP : 0 < k := Nat.succ_le_iff.mp ((Nat.le_floor_iff huP).mpr (by simpa using hu1))
    have hfloor : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hf0 : 0 ≤ f := sub_nonneg.mpr hk
    have hf1 : f ≤ 1 := by
      dsimp [f]
      linarith
    have hz1 : 1 ≤ z := Real.one_le_rpow hY1 hf0
    have hzP : 0 < z := zero_lt_one.trans_le hz1
    have hzY : z ≤ Y := (Real.rpow_le_rpow_of_exponent_le hY1 hf1).trans_eq (Real.rpow_one _)
    have hv1 : 1 ≤ (v : ℝ) := by
      exact_mod_cast (le_max_left 1 (⌊z / 8⌋₊ : ℕ))
    have hvF : (⌊z / 8⌋₊ : ℝ) ≤ v := by
      exact_mod_cast (le_max_right 1 (⌊z / 8⌋₊ : ℕ))
    have hvY8 : (v : ℝ) ≤ Y / 8 := by
      rw [Nat.cast_max]
      apply max_le
      · simpa only [Nat.cast_one] using (show 1 ≤ Y / 8 by linarith [show 8 ≤ Y from hY8])
      · exact (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right hzY (by norm_num))
    have hvz : (v : ℝ) ≤ z := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le hz1 ((Nat.floor_le (by positivity)).trans (by linarith))
    have hvLow : z / 16 ≤ v := by
      by_cases hz16 : z ≤ 16
      · linarith
      · have hF := Nat.lt_floor_add_one (z / 8)
        linarith
    have hvY : v ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hYP.le).mpr (by linarith)
    have hPrimes (p : ℕ) (hp : p ∈ P) : p.Prime ∧ v < p ∧ p ≤ ⌊Y⌋₊ := by
      have hh := (Finset.mem_sdiff.mp hp).1
      have hh' := Nat.prime_of_mem_primesLE hh
      refine ⟨hh', ?_, Nat.le_of_mem_primesLE hh⟩
      have hv8 : v ≤ ⌊Y/8⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hvY8
      have hpc : ⌊Y/8⌋₊ < p := by
        apply lt_of_not_ge
        intro h
        exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h, hh'⟩)
      exact hv8.trans_lt hpc
    have hZY : Y^k * z = x := by
      change Y^k * Y ^ f = x
      rw [← Real.rpow_natCast, ← Real.rpow_add hYP]
      have hku : (k : ℝ) + f = u := by
        dsimp [f]
        ring
      rw [hku, Real.rpow_def_of_pos hYP, mul_comm G u, huG]
      exact Real.exp_log hxpos
    have hN : ⌊Y⌋₊^k * v ≤ ⌊x⌋₊ := by
      apply (Nat.le_floor_iff hxpos.le).mpr
      push_cast
      exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hYP.le) k)
        hvz (Nat.cast_nonneg _) (by positivity)).trans_eq hZY
    have hchoose : (P.card.choose k : ℝ) * (v : ℝ) ≤ smoothCount ⌊Y⌋₊ ⌊x⌋₊ := by
      exact_mod_cast choose_mul_le_smoothCount_of_disjoint_primes P hPrimes hvY hN
    have hb' : c * Y / G ≤ P.card := hb
    have hYgrow : 2 / c ≤ Y / L := hyl
    have hcross : 2 * L ≤ c * Y := by
      have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mp hYgrow) hc.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hh
    have hkReal : 2 * (k : ℝ) ≤ P.card := by
      have hU : 2 * u ≤ c * Y / G :=
        (le_div_iff₀ hG).mpr (by simpa only [mul_assoc, huG] using hcross)
      exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans (hU.trans hb')
    have hnk : 2 * k ≤ P.card := by exact_mod_cast hkReal
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hkP
    let a := (c / 2) * Y / L
    have ha : 0 < a := by
      dsimp [a]
      positivity
    have hratio : a ≤ (P.card : ℝ) / (2 * k) := by
      calc
        _ ≤ (c/2)*Y / ((k : ℝ)*G) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            ((mul_le_mul_of_nonneg_right hk hG.le).trans_eq huG)
        _ = (c*Y/G) / (2*(k : ℝ)) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hb' (by positivity)
    have hpower := (pow_le_pow_left₀ ha.le hratio k).trans
      (half_ratio_pow_le_choose P.card k hkP hnk)
    let R := a^k * (z/16)
    have hR : 0 < R := by
      dsimp [R]
      positivity
    have hRle : R ≤ (smoothCount ⌊Y⌋₊ ⌊x⌋₊ : ℝ) :=
      (mul_le_mul hpower hvLow (by positivity) (by positivity)).trans hchoose
    have hlg : Real.log R = (k : ℝ) * (Real.log (c/2) + G - L₂) + f * G - Real.log 16 := by
      have ha' : Real.log a = Real.log (c/2) + G - L₂ := by
        change Real.log ((c/2)*Y/L) = _
        rw [Real.log_div (by positivity) hL.ne', Real.log_mul (by positivity) hYP.ne']
      have hz' : Real.log (z/16) = f * G - Real.log 16 := by
        change Real.log (Y^f/16) = _
        rw [Real.log_div hzP.ne' (by norm_num), Real.log_rpow hYP]
      change Real.log (a^k * (z/16)) = _
      rw [Real.log_mul (pow_ne_zero _ ha.ne') (by positivity), Real.log_pow, ha', hz']
      ring
    have hLogR : L - u*L₂ - D*u ≤ Real.log R := by
      have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (c/2))) (Nat.cast_nonneg (α := ℝ) k)
      have h₂ := mul_le_mul_of_nonneg_right hk (abs_nonneg (Real.log (c/2)))
      have h₃ := (le_abs_self (Real.log 16)).trans
        (le_mul_of_one_le_left (abs_nonneg (Real.log 16)) hu1)
      have h₄ := mul_nonneg hf0 hl₂.le
      rw [hlg]
      dsimp [D, f] at *
      nlinarith only [h₁,h₂,h₃,h₄,huG]
    have hExpr : x * Real.exp ((-1 + -D / L₂) * u * L₂) =
        Real.exp (L - u * L₂ - D*u) := by
      rw [← Real.exp_log hxpos, ← Real.exp_add]
      congr 1
      field_simp <;> ring
    change x * Real.exp ((-1 + -D/L₂)*u*L₂) ≤ (smoothCount ⌊Y⌋₊ ⌊x⌋₊ : ℝ)
    rw [hExpr]
    exact ((Real.exp_le_exp.mpr hLogR).trans_eq (Real.exp_log hR)).trans hRle

end Ch15
end
