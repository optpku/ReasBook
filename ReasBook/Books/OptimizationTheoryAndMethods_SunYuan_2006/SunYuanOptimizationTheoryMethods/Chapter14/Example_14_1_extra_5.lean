/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import SunYuanOptimizationTheoryMethods.Chapter14.LocallyLipschitzAt

noncomputable section

/-!  The fallback source text for `(14.1.43)`-`(14.1.45)` states the printed branch formula and
then claims that the resulting function is Lipschitz on `[-1, 1]`. The literal printed affine
branch is incompatible with that later Lipschitz claim, and this repository has no authoritative
`source/` material or local erratum that justifies replacing the printed formula by a corrected
one. This file therefore records a diagnostic continuity-preserving candidate encoding together
with the closed-ball Lipschitz estimate verified for that candidate. -/

/-- The interval `[-1, 1]` used in Example 14.1-extra-5. -/
def example141Extra5Domain : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

/-- The dyadic shell index attached to `x ≠ 0`, obtained from the binary ceiling logarithm of
`|x|⁻¹`. This selects the shell used in the diagnostic candidate branch. -/
def example141Extra5DyadicIndex (x : ℝ) : ℤ :=
  Int.clog 2 |x|⁻¹

/-- The nonzero branch of the current diagnostic candidate encoding. The dyadic constant is chosen
so that adjacent shell formulas agree at the overlapping dyadic endpoints. -/
def example141Extra5NonzeroValue (x : ℝ) : ℝ :=
  let k := example141Extra5DyadicIndex x
  ((-1 : ℝ) ^ (k + 1)) * (((2 : ℝ) ^ (2 - k)) - 3 * |x|)

/-- Diagnostic candidate encoding of the printed branch formula, written as an even function on
`[-1, 1]` with value `0` at the origin and extended by `0` outside that interval. -/
def example141Extra5Function (x : ℝ) : ℝ :=
  if (-1 : ℝ) ≤ x ∧ x ≤ 1 then
    if x = 0 then 0 else example141Extra5NonzeroValue x
  else
    0

/-- Helper for Example 14 1 extra 5: on `example141Extra5Domain \ {0}`, the owner function is
exactly its nonzero branch. -/
theorem example141Extra5Function_eq_nonzero_of_memDomain
    (x : ℝ) (hx : x ∈ example141Extra5Domain) (hx0 : x ≠ 0) :
    example141Extra5Function x = example141Extra5NonzeroValue x := by
  -- Unfold the piecewise owner once and discharge the relevant branch conditions.
  have hx' : (-1 : ℝ) ≤ x ∧ x ≤ 1 := by
    simpa [example141Extra5Domain] using hx
  simp [example141Extra5Function, hx', hx0]

/-- Helper for Example 14 1 extra 5: the positive dyadic endpoint `(2 : ℝ) ^ (-(n : ℤ))`. -/
def example141Extra5DyadicEndpoint (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ))

/-- Helper for Example 14 1 extra 5: the dyadic endpoint is the expected power of `1 / 2`. -/
theorem example141Extra5DyadicEndpoint_eq_halfPow (n : ℕ) :
    example141Extra5DyadicEndpoint n = (1 / 2 : ℝ) ^ n := by
  -- Rewrite the integer power with negative exponent as an inverse natural power.
  simp [example141Extra5DyadicEndpoint, one_div, zpow_neg, zpow_natCast, inv_pow]

/-- The defining origin clause of `(14.1.43)` gives `f(0) = 0`. -/
theorem example141Extra5Function_zero :
    example141Extra5Function 0 = 0 := by
  -- The origin lies in the diagnostic domain, so the inner `x = 0` branch applies.
  have h0 : (-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := by
    norm_num
  simp [example141Extra5Function, h0]

/-- Helper for Example 14 1 extra 5: the dyadic index is constant on the interior of one positive
shell. -/
theorem example141Extra5DyadicIndex_eq_of_memDyadicShellInterior
    (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ (-(k - 1)))) :
    example141Extra5DyadicIndex x = k := by
  have hxPos : 0 < x := lt_trans (zpow_pos (by positivity : (0 : ℝ) < 2) _) hx.1
  have hxInvPos : 0 < x⁻¹ := inv_pos.mpr hxPos
  rw [example141Extra5DyadicIndex, abs_of_pos hxPos]
  apply le_antisymm
  · -- The left shell boundary controls the ceiling logarithm from above.
    refine (Int.le_zpow_iff_clog_le (R := ℝ) (by norm_num : 1 < 2) hxInvPos).mp ?_
    have hxInvLe : x⁻¹ ≤ ((2 : ℝ) ^ (-k))⁻¹ :=
      (inv_le_inv₀ hxPos (zpow_pos (by positivity : (0 : ℝ) < 2) _)).2 (le_of_lt hx.1)
    simpa [zpow_neg] using hxInvLe
  · -- The strict right shell boundary forces the logarithm to be strictly larger than `k - 1`.
    have hxInvLt : ((2 : ℝ) ^ (k - 1)) < x⁻¹ := by
      have hxInvLt' : ((2 : ℝ) ^ (-(k - 1)))⁻¹ < x⁻¹ :=
        (inv_lt_inv₀ (zpow_pos (by positivity : (0 : ℝ) < 2) _) hxPos).2 hx.2
      have hpowInv : ((2 : ℝ) ^ (-(k - 1)))⁻¹ = (2 : ℝ) ^ (k - 1) := by
        rw [zpow_neg, inv_inv]
      rwa [hpowInv] at hxInvLt'
    have hkPred : k - 1 < Int.clog 2 x⁻¹ :=
      (Int.zpow_lt_iff_lt_clog (R := ℝ) (by norm_num : 1 < 2) hxInvPos).mp hxInvLt
    linarith

/-- Helper for Example 14 1 extra 5: evaluating the dyadic index at a dyadic endpoint recovers the
endpoint index. -/
theorem example141Extra5DyadicIndex_dyadicEndpoint (k : ℤ) :
    example141Extra5DyadicIndex ((2 : ℝ) ^ (-k)) = k := by
  -- At an exact dyadic endpoint, the defining inverse is a pure power of `2`.
  rw [example141Extra5DyadicIndex, abs_of_pos (zpow_pos (by positivity : (0 : ℝ) < 2) _)]
  rw [zpow_neg, inv_inv]
  simpa using (Int.clog_zpow (R := ℝ) (b := 2) (by norm_num : 1 < 2) k)

/-- On each positive dyadic shell, the current diagnostic candidate recovers its affine branch
with the continuity-preserving dyadic constant. -/
theorem example141Extra5Function_eq_sourceFormula_of_memDyadicShell
    (k : ℤ) (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hxk : x ∈ Set.Ioc ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ (-(k - 1)))) :
    example141Extra5Function x =
      ((-1 : ℝ) ^ (k + 1)) * (((2 : ℝ) ^ (2 - k)) - 3 * x) := by
  have hxDom : x ∈ example141Extra5Domain :=
    ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) hx.1.le, hx.2⟩
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  -- First reduce to the nonzero owner branch on the diagnostic domain.
  rw [example141Extra5Function_eq_nonzero_of_memDomain x hxDom hx0, example141Extra5NonzeroValue]
  rw [abs_of_pos hx.1]
  rcases lt_or_eq_of_le hxk.2 with hxUpper | rfl
  · -- On the open shell interior, the dyadic index is exactly `k`.
    rw [example141Extra5DyadicIndex_eq_of_memDyadicShellInterior k ⟨hxk.1, hxUpper⟩]
  · -- At the shared dyadic endpoint, the index drops to `k - 1`, but the adjacent affine
    -- formulas agree there by construction.
    rw [example141Extra5DyadicIndex_dyadicEndpoint (k - 1)]
    have hpowNeg : (2 : ℝ) ^ (-(k - 1)) = (2 : ℝ) ^ (1 - k) := by
      congr 1
      ring
    have hpowInner : (2 : ℝ) ^ (2 - (k - 1)) = (2 : ℝ) ^ (3 - k) := by
      congr 1
      ring
    have hsignLeft : (-1 : ℝ) ^ (k - 1 + 1) = (-1 : ℝ) ^ k := by
      congr 1
      ring
    have hpow3 : (2 : ℝ) ^ (3 - k) = 4 * (2 : ℝ) ^ (1 - k) := by
      rw [show (3 - k : ℤ) = 2 + (1 - k) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have hpow2 : (2 : ℝ) ^ (2 - k) = 2 * (2 : ℝ) ^ (1 - k) := by
      rw [show (2 - k : ℤ) = 1 + (1 - k) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    have hsign : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
      rw [show (k + 1 : ℤ) = k + 1 by ring, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
      ring
    rw [hsignLeft, hpowInner, hpowNeg, hpow3, hpow2, hsign]
    ring

/-- The symmetry clause `(14.1.44)` holds on `[-1, 0)`. -/
theorem example141Extra5Function_even (x : ℝ) (hx : x ∈ Set.Ico (-1 : ℝ) 0) :
    example141Extra5Function x = example141Extra5Function (-x) := by
  have hnegPos : 0 < -x := neg_pos.mpr hx.2
  have hxDom : x ∈ example141Extra5Domain := by
    constructor
    · exact hx.1
    · exact le_of_lt (lt_trans hx.2 zero_lt_one)
  have hnegDom : -x ∈ example141Extra5Domain := by
    constructor
    · exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) hnegPos.le
    · nlinarith [hx.1]
  have hx0 : x ≠ 0 := hx.2.ne
  have hneg0 : -x ≠ 0 := neg_ne_zero.mpr hx0
  -- Both inputs lie on the nonzero branch, and the branch depends only on `|x|`.
  rw [example141Extra5Function_eq_nonzero_of_memDomain x hxDom hx0]
  rw [example141Extra5Function_eq_nonzero_of_memDomain (-x) hnegDom hneg0]
  simp [example141Extra5NonzeroValue, example141Extra5DyadicIndex, abs_of_neg hx.2,
    abs_of_pos hnegPos]

/-- Helper for Example 14 1 extra 5: every positive dyadic endpoint is strictly positive. -/
theorem example141Extra5DyadicEndpoint_pos (n : ℕ) :
    0 < example141Extra5DyadicEndpoint n := by
  -- Rewrite to the natural power of `1 / 2`, whose positivity is immediate.
  rw [example141Extra5DyadicEndpoint_eq_halfPow]
  exact pow_pos (by norm_num) _

/-- Helper for Example 14 1 extra 5: every positive dyadic endpoint lies in `(0, 1]`. -/
theorem example141Extra5DyadicEndpoint_le_one (n : ℕ) :
    example141Extra5DyadicEndpoint n ≤ 1 := by
  -- The factor `1 / 2` is in `[0, 1]`, so all of its powers stay below `1`.
  rw [example141Extra5DyadicEndpoint_eq_halfPow]
  exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)

/-- Helper for Example 14 1 extra 5: every positive dyadic endpoint belongs to the diagnostic
domain `[-1, 1]`. -/
theorem example141Extra5DyadicEndpoint_memDomain (n : ℕ) :
    example141Extra5DyadicEndpoint n ∈ example141Extra5Domain := by
  constructor
  · exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (example141Extra5DyadicEndpoint_pos n).le
  · exact example141Extra5DyadicEndpoint_le_one n

/-- Helper for Example 14 1 extra 5: no positive dyadic endpoint vanishes. -/
theorem example141Extra5DyadicEndpoint_ne_zero (n : ℕ) :
    example141Extra5DyadicEndpoint n ≠ 0 := by
  rw [example141Extra5DyadicEndpoint_eq_halfPow]
  exact pow_ne_zero _ (by norm_num)

/-- Helper for Example 14 1 extra 5: the dyadic endpoints decrease with the index. -/
theorem example141Extra5DyadicEndpoint_antitone {m n : ℕ} (h : m ≤ n) :
    example141Extra5DyadicEndpoint n ≤ example141Extra5DyadicEndpoint m := by
  -- Higher dyadic indices correspond to smaller powers of `1 / 2`.
  rw [example141Extra5DyadicEndpoint_eq_halfPow, example141Extra5DyadicEndpoint_eq_halfPow]
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) h

/-- Helper for Example 14 1 extra 5: the owner function takes the expected signed value on each
dyadic endpoint. -/
theorem example141Extra5Function_eq_dyadicEndpoint (n : ℕ) :
    example141Extra5Function (example141Extra5DyadicEndpoint n) =
      ((-1 : ℝ) ^ ((n : ℤ) + 1)) * example141Extra5DyadicEndpoint n := by
  -- The endpoint lies in the domain and on the nonzero branch, so only the endpoint index remains.
  rw [example141Extra5Function_eq_nonzero_of_memDomain _
      (example141Extra5DyadicEndpoint_memDomain n)
      (example141Extra5DyadicEndpoint_ne_zero n)]
  have hindex :
      example141Extra5DyadicIndex (example141Extra5DyadicEndpoint n) = n := by
    simpa [example141Extra5DyadicEndpoint] using
      example141Extra5DyadicIndex_dyadicEndpoint (n : ℤ)
  rw [example141Extra5NonzeroValue, hindex]
  rw [abs_of_pos (example141Extra5DyadicEndpoint_pos n)]
  have hpow2 : (2 : ℝ) ^ (2 - (n : ℤ)) = 4 * example141Extra5DyadicEndpoint n := by
    rw [example141Extra5DyadicEndpoint, show (2 - (n : ℤ) : ℤ) = 2 + -(n : ℤ) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [hpow2]
  ring

/-- Helper for Example 14 1 extra 5: the shell formula extends from the open shell interior to the
closed dyadic shell by evaluating the left endpoint separately. -/
theorem example141Extra5Function_eq_sourceFormula_of_memClosedDyadicShell
    (n : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (example141Extra5DyadicEndpoint (n + 1)) (example141Extra5DyadicEndpoint n)) :
    example141Extra5Function x =
      ((-1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) + 1)) *
        (((2 : ℝ) ^ (2 - (((n + 1 : ℕ) : ℤ))) - 3 * x)) := by
  rcases lt_or_eq_of_le hx.1 with hxLeft | rfl
  · -- Interior points are handled by the already-proved open-shell formula.
    have hx01 : x ∈ Set.Ioc (0 : ℝ) 1 := by
      constructor
      · exact lt_trans (example141Extra5DyadicEndpoint_pos (n + 1)) hxLeft
      · exact le_trans hx.2 (example141Extra5DyadicEndpoint_le_one n)
    have hxShell :
        x ∈ Set.Ioc ((2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ)))
          ) ((2 : ℝ) ^ (-((((n + 1 : ℕ) : ℤ) - 1)))) := by
      have hxShell' :
          x ∈ Set.Ioc (example141Extra5DyadicEndpoint (n + 1)) (example141Extra5DyadicEndpoint n) :=
        ⟨hxLeft, hx.2⟩
      simpa [example141Extra5DyadicEndpoint,
        show -((((n + 1 : ℕ) : ℤ) - 1)) = -((n : ℤ)) by norm_num]
        using hxShell'
    simpa using
      example141Extra5Function_eq_sourceFormula_of_memDyadicShell (((n + 1 : ℕ) : ℤ)) x hx01 hxShell
  · -- At the left endpoint, use the explicit endpoint value instead of reopening the `clog` case.
    rw [example141Extra5Function_eq_dyadicEndpoint (n + 1)]
    have hpow2 : (2 : ℝ) ^ (2 - (((n + 1 : ℕ) : ℤ))) =
        4 * example141Extra5DyadicEndpoint (n + 1) := by
      rw [example141Extra5DyadicEndpoint,
        show (2 - (((n + 1 : ℕ) : ℤ)) : ℤ) = 2 + -(((n + 1 : ℕ) : ℤ)) by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [hpow2]
    ring

/-- Helper for Example 14 1 extra 5: each closed dyadic shell is `3`-Lipschitz. -/
theorem example141Extra5Function_lipschitzOnClosedDyadicShell (n : ℕ) :
    LipschitzOnWith 3 example141Extra5Function
      (Set.Icc (example141Extra5DyadicEndpoint (n + 1)) (example141Extra5DyadicEndpoint n)) := by
  -- Once the shell formula is available on the closed shell, the slope bound is the affine
  -- slope `3`.
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  rw [Real.dist_eq,
    example141Extra5Function_eq_sourceFormula_of_memClosedDyadicShell n x hx,
    example141Extra5Function_eq_sourceFormula_of_memClosedDyadicShell n y hy,
    Real.dist_eq]
  let a : ℝ := (-1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) + 1)
  let b : ℝ := (2 : ℝ) ^ (2 - (((n + 1 : ℕ) : ℤ)))
  have hlin : a * (b - 3 * x) - a * (b - 3 * y) = a * (3 * (y - x)) := by
    dsimp [a, b]
    ring
  have hsign : |a| = 1 := by
    dsimp [a]
    simp [abs_zpow]
  rw [hlin, abs_mul, hsign, one_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    abs_sub_comm]
  norm_num

/-- Helper for Example 14 1 extra 5: two adjacent closed intervals with the same Lipschitz
constant glue to a Lipschitz bound on their union interval. -/
theorem lipschitzOnWithIccGlue {K : NNReal} {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (habLip : LipschitzOnWith K f (Set.Icc a b))
    (hbcLip : LipschitzOnWith K f (Set.Icc b c)) :
    LipschitzOnWith K f (Set.Icc a c) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  rcases le_total x b with hxb | hbx
  · rcases le_total y b with hyb | hby
    · exact habLip.dist_le_mul x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
    · have hx' : x ∈ Set.Icc a b := ⟨hx.1, hxb⟩
      have hy' : y ∈ Set.Icc b c := ⟨hby, hy.2⟩
      have hbLeft : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
      have hbRight : b ∈ Set.Icc b c := ⟨le_rfl, hbc⟩
      calc
        dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
        _ ≤ K * dist x b + K * dist b y := by
          exact add_le_add (habLip.dist_le_mul x hx' b hbLeft) (hbcLip.dist_le_mul b hbRight y hy')
        _ = K * dist x y := by
          have hdist : dist x b + dist b y = dist x y := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
            rw [abs_of_nonpos (sub_nonpos.mpr hxb), abs_of_nonpos (sub_nonpos.mpr hby),
              abs_of_nonpos (sub_nonpos.mpr (le_trans hxb hby))]
            ring
          simpa [mul_add] using congrArg (fun t : ℝ ↦ (K : ℝ) * t) hdist
  · rcases le_total y b with hyb | hby
    · have hy' : y ∈ Set.Icc a b := ⟨hy.1, hyb⟩
      have hx' : x ∈ Set.Icc b c := ⟨hbx, hx.2⟩
      have hbLeft : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
      have hbRight : b ∈ Set.Icc b c := ⟨le_rfl, hbc⟩
      calc
        dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
        _ ≤ K * dist x b + K * dist b y := by
          exact add_le_add (hbcLip.dist_le_mul x hx' b hbRight) (habLip.dist_le_mul b hbLeft y hy')
        _ = K * dist x y := by
          have hdist : dist x b + dist b y = dist x y := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
            rw [abs_of_nonneg (sub_nonneg.mpr hbx), abs_of_nonneg (sub_nonneg.mpr hyb),
              abs_of_nonneg (sub_nonneg.mpr (le_trans hyb hbx))]
            ring
          simpa [mul_add] using congrArg (fun t : ℝ ↦ (K : ℝ) * t) hdist
    · exact hbcLip.dist_le_mul x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩

/-- Helper for Example 14 1 extra 5: the positive tail `[2 ^ (-(n + 1)), 1]` inherits the same
`3`-Lipschitz bound by gluing adjacent closed shells. -/
theorem example141Extra5Function_lipschitzOnPositiveTail :
    ∀ n : ℕ, LipschitzOnWith 3 example141Extra5Function
      (Set.Icc (example141Extra5DyadicEndpoint (n + 1)) 1)
  | 0 => by
      simpa [example141Extra5DyadicEndpoint] using
        example141Extra5Function_lipschitzOnClosedDyadicShell 0
  | n + 1 => by
      -- Glue the next shell `[2 ^ (-(n + 2)), 2 ^ (-(n + 1))]` to the previously controlled tail.
      refine lipschitzOnWithIccGlue
        (example141Extra5DyadicEndpoint_antitone (Nat.le_succ (n + 1)))
        (example141Extra5DyadicEndpoint_le_one (n + 1))
        (example141Extra5Function_lipschitzOnClosedDyadicShell (n + 1))
        (example141Extra5Function_lipschitzOnPositiveTail n)

/-- Helper for Example 14 1 extra 5: the origin-to-positive estimate follows by moving first to
the left endpoint of the containing shell and then along that shell. -/
theorem example141Extra5Function_zeroDist_le_threeMul (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    dist (example141Extra5Function 0) (example141Extra5Function z) ≤ (3 : ℝ) * dist 0 z := by
  rcases eq_or_lt_of_le hz0 with rfl | hzPos
  · simp [example141Extra5Function_zero]
  · obtain ⟨n, hnLeft, hnRight⟩ :=
      exists_nat_pow_near_of_lt_one hzPos hz1 (by norm_num : 0 < (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hzShell :
        z ∈ Set.Icc (example141Extra5DyadicEndpoint (n + 1))
          (example141Extra5DyadicEndpoint n) := by
      rw [example141Extra5DyadicEndpoint_eq_halfPow, example141Extra5DyadicEndpoint_eq_halfPow]
      exact ⟨le_of_lt hnLeft, hnRight⟩
    have hEndpointMem :
        example141Extra5DyadicEndpoint (n + 1) ∈
          Set.Icc (example141Extra5DyadicEndpoint (n + 1)) (example141Extra5DyadicEndpoint n) :=
      ⟨le_rfl, example141Extra5DyadicEndpoint_antitone (Nat.le_succ n)⟩
    have hEndpoint :
        dist (example141Extra5Function 0)
            (example141Extra5Function (example141Extra5DyadicEndpoint (n + 1))) ≤
          (3 : ℝ) * dist 0 (example141Extra5DyadicEndpoint (n + 1)) := by
      rw [example141Extra5Function_zero,
        example141Extra5Function_eq_dyadicEndpoint (n + 1), Real.dist_eq, Real.dist_eq]
      have hsign : |(-1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) + 1)| = 1 := by
        simp [abs_zpow]
      simpa [sub_eq_add_neg, abs_mul, hsign,
        abs_of_nonneg (example141Extra5DyadicEndpoint_pos (n + 1)).le] using
        (show example141Extra5DyadicEndpoint (n + 1) ≤
            (3 : ℝ) * example141Extra5DyadicEndpoint (n + 1) by
          nlinarith [example141Extra5DyadicEndpoint_pos (n + 1)])
    have hShell :=
      example141Extra5Function_lipschitzOnClosedDyadicShell n |>.dist_le_mul
        (example141Extra5DyadicEndpoint (n + 1)) hEndpointMem z hzShell
    calc
      dist (example141Extra5Function 0) (example141Extra5Function z) ≤
          dist (example141Extra5Function 0)
            (example141Extra5Function (example141Extra5DyadicEndpoint (n + 1))) +
            dist (example141Extra5Function (example141Extra5DyadicEndpoint (n + 1)))
              (example141Extra5Function z) := dist_triangle _ _ _
      _ ≤ (3 : ℝ) * dist 0 (example141Extra5DyadicEndpoint (n + 1)) +
          (3 : ℝ) * dist (example141Extra5DyadicEndpoint (n + 1)) z := add_le_add hEndpoint hShell
      _ = (3 : ℝ) * dist 0 z := by
        have hdist :
            dist 0 (example141Extra5DyadicEndpoint (n + 1)) +
                dist (example141Extra5DyadicEndpoint (n + 1)) z =
              dist 0 z := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_sub_comm (example141Extra5DyadicEndpoint (n + 1)) z]
          rw [abs_of_nonpos (by linarith [example141Extra5DyadicEndpoint_pos (n + 1)]),
            abs_of_nonneg (sub_nonneg.mpr hzShell.1), abs_of_nonpos (by linarith [hz0])]
          ring
        simpa [mul_add] using congrArg (fun t : ℝ ↦ (3 : ℝ) * t) hdist

/-- Helper for Example 14 1 extra 5: on the positive half-interval, the function is `3`-Lipschitz
once the left endpoint is chosen from the shell of the smaller point. -/
theorem example141Extra5Function_posDist_le_threeMul (y z : ℝ)
    (hy0 : 0 ≤ y) (hyz : y ≤ z) (hz1 : z ≤ 1) :
    dist (example141Extra5Function y) (example141Extra5Function z) ≤ (3 : ℝ) * dist y z := by
  rcases eq_or_lt_of_le hy0 with rfl | hyPos
  · simpa [example141Extra5Function_zero] using
      example141Extra5Function_zeroDist_le_threeMul z hyz hz1
  · obtain ⟨n, hnLeft, hnRight⟩ :=
      exists_nat_pow_near_of_lt_one hyPos (le_trans hyz hz1) (by norm_num : 0 < (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hyMem : y ∈ Set.Icc (example141Extra5DyadicEndpoint (n + 1)) 1 := by
      constructor
      · rw [example141Extra5DyadicEndpoint_eq_halfPow]
        exact le_of_lt hnLeft
      · exact le_trans hyz hz1
    have hzMem : z ∈ Set.Icc (example141Extra5DyadicEndpoint (n + 1)) 1 := by
      constructor
      · exact le_trans hyMem.1 hyz
      · exact hz1
    simpa using
      (example141Extra5Function_lipschitzOnPositiveTail n).dist_le_mul y hyMem z hzMem

/-- Helper for Example 14 1 extra 5: on the diagnostic domain, the owner function depends only on
`|x|`. -/
theorem example141Extra5Function_eq_abs_of_memDomain (x : ℝ) (hx : x ∈ example141Extra5Domain) :
    example141Extra5Function x = example141Extra5Function |x| := by
  rcases le_or_gt 0 x with hx0 | hxNeg
  · -- On the nonnegative side, `|x| = x`.
    rw [abs_of_nonneg hx0]
  · -- On the negative side, the proved evenness rewrites the value at `x`
    -- to the value at `-x = |x|`.
    have hxIco : x ∈ Set.Ico (-1 : ℝ) 0 := ⟨hx.1, hxNeg⟩
    rw [abs_of_neg hxNeg]
    simpa using example141Extra5Function_even x hxIco

/-- The closed-ball Lipschitz estimate used in Example 14 1 extra 5: the diagnostic candidate
function satisfies a `3`-Lipschitz estimate on `[-1, 1] = Metric.closedBall (0 : ℝ) 1`. -/
theorem example141Extra5Function_lipschitzOnClosedBall :
    LipschitzOnWith 3 example141Extra5Function (Metric.closedBall (0 : ℝ) 1) := by
  -- Order the two points in the closed ball and reduce to the positive, negative, or mixed-sign
  -- estimate already proved above.
  refine LipschitzOnWith.of_dist_le_mul ?_
  have hordered :
      ∀ {u v : ℝ},
        u ∈ Metric.closedBall (0 : ℝ) 1 →
        v ∈ Metric.closedBall (0 : ℝ) 1 →
        u ≤ v →
        dist (example141Extra5Function u) (example141Extra5Function v) ≤
          (3 : ℝ) * dist u v := by
    intro u v hu hv huv
    have huAbs : |u| ≤ 1 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hu
    have hvAbs : |v| ≤ 1 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hv
    have huDom : u ∈ example141Extra5Domain := by
      simpa [example141Extra5Domain, abs_le] using huAbs
    have hvDom : v ∈ example141Extra5Domain := by
      simpa [example141Extra5Domain, abs_le] using hvAbs
    rcases le_or_gt 0 u with hu0 | huNeg
    · -- Ordered points on the nonnegative half-line are controlled by the positive-tail theorem.
      have hv0 : 0 ≤ v := le_trans hu0 huv
      have hv1 : v ≤ 1 := by
        rwa [abs_of_nonneg hv0] at hvAbs
      exact example141Extra5Function_posDist_le_threeMul u v hu0 huv hv1
    · rcases le_or_gt v 0 with hv0 | hvPos
      · -- Ordered points on the nonpositive half-line reduce to the positive case by evenness.
        have hu0' : u ≤ 0 := huNeg.le
        have huAbsEq : example141Extra5Function u = example141Extra5Function (-u) := by
          simpa [abs_of_nonpos hu0', neg_neg] using
            example141Extra5Function_eq_abs_of_memDomain u huDom
        have hvAbsEq : example141Extra5Function v = example141Extra5Function (-v) := by
          simpa [abs_of_nonpos hv0, neg_neg] using
            example141Extra5Function_eq_abs_of_memDomain v hvDom
        have hneg0 : 0 ≤ -v := by
          linarith
        have hnegOrdered : -v ≤ -u := by
          linarith
        have hu1 : -u ≤ 1 := by
          rwa [abs_of_nonpos hu0'] at huAbs
        have hpos :=
          example141Extra5Function_posDist_le_threeMul (-v) (-u) hneg0 hnegOrdered hu1
        calc
          dist (example141Extra5Function u) (example141Extra5Function v) =
              dist (example141Extra5Function (-v)) (example141Extra5Function (-u)) := by
            rw [huAbsEq, hvAbsEq, dist_comm]
          _ ≤ (3 : ℝ) * dist (-v) (-u) := hpos
          _ = (3 : ℝ) * dist u v := by
            rw [Real.dist_eq, Real.dist_eq]
            congr 1
            simp [sub_eq_add_neg, add_comm]
      · -- Opposite-sign pairs are handled by the triangle inequality through `0`.
        have hu0' : u ≤ 0 := huNeg.le
        have huAbsEq : example141Extra5Function u = example141Extra5Function (-u) := by
          simpa [abs_of_nonpos hu0', neg_neg] using
            example141Extra5Function_eq_abs_of_memDomain u huDom
        have huNonneg : 0 ≤ -u := by
          linarith
        have hu1 : -u ≤ 1 := by
          rwa [abs_of_nonpos hu0'] at huAbs
        have hv0' : 0 ≤ v := hvPos.le
        have hv1 : v ≤ 1 := by
          rwa [abs_of_nonneg hv0'] at hvAbs
        have huZero :
            dist (example141Extra5Function (-u)) (example141Extra5Function 0) ≤
              (3 : ℝ) * dist 0 (-u) := by
          simpa [dist_comm] using
            example141Extra5Function_zeroDist_le_threeMul (-u) huNonneg hu1
        have hvZero :
            dist (example141Extra5Function 0) (example141Extra5Function v) ≤
              (3 : ℝ) * dist 0 v :=
          example141Extra5Function_zeroDist_le_threeMul v hv0' hv1
        have hdist : dist 0 (-u) + dist 0 v = dist u v := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
          rw [abs_of_nonpos (by linarith [huNonneg]), abs_of_nonpos (by linarith [hv0'])]
          have huvNonpos : u - v ≤ 0 := by
            linarith
          rw [abs_of_nonpos huvNonpos]
          ring
        calc
          dist (example141Extra5Function u) (example141Extra5Function v) ≤
              dist (example141Extra5Function u) (example141Extra5Function 0) +
                dist (example141Extra5Function 0) (example141Extra5Function v) := by
            exact dist_triangle _ _ _
          _ = dist (example141Extra5Function (-u)) (example141Extra5Function 0) +
                dist (example141Extra5Function 0) (example141Extra5Function v) := by
            rw [huAbsEq]
          _ ≤ (3 : ℝ) * dist 0 (-u) + (3 : ℝ) * dist 0 v := add_le_add huZero hvZero
          _ = (3 : ℝ) * dist u v := by
            simpa [mul_add] using congrArg (fun t : ℝ ↦ (3 : ℝ) * t) hdist
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hordered hx hy hxy
  · simpa [dist_comm] using hordered hy hx hyx

/-- Example 14 1 extra 5: a local Lipschitz witness at the origin for the current diagnostic
candidate. -/
instance example141Extra5LocallyLipschitzAtZero :
    LocallyLipschitzAt example141Extra5Function (0 : ℝ) := by
  -- Use the closed ball of radius `1`, which is exactly the diagnostic interval `[-1, 1]`.
  refine locallyLipschitzAt_of_closedBall (K := (3 : NNReal)) ?_
  exact ⟨1, by norm_num, example141Extra5Function_lipschitzOnClosedBall⟩

/- Diagnostic note: the printed branch formulas for Chapter 14 Example 14.1-extra-5 conflict with
the source Lipschitz claim, and no authoritative `source/` file or erratum is available in this
repository. This file therefore records the diagnostic candidate owner
`example141Extra5Function` together with the closed-ball Lipschitz estimate proved above. -/
/-! sun_yuan_otm_ch14_example_14_1_extra_5_0611: diagnostic candidate owner retained with its
verified closed-ball Lipschitz estimate. -/
#check example141Extra5Function

#print axioms example141Extra5Function_lipschitzOnClosedBall
#print axioms example141Extra5DyadicIndex
#print axioms example141Extra5NonzeroValue
#print axioms example141Extra5Function
