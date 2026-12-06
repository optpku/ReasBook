/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_22
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Prime.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence

/-! Shoup's Algorithm AKS (PDF p. 568, Figure 21.1).
The first branch uses the finite exponent test for general perfect powers.
The candidate search stops at the first admissible value; n itself is
admissible for n > 1, so the fuel n−1 suffices. -/

public section

namespace AKS

/-- The bound `2·len(n)·⌊r^(1/2)⌋ + 1` on the loop range of step 5 of Algorithm AKS, with
`len(n) = Nat.size n` and `⌊r^(1/2)⌋ = Nat.sqrt r`. The loop runs `j = 1, …, bound`. -/
def aksLoopBound (n r : ℕ) : ℕ := 2 * Nat.size n * Nat.sqrt r + 1

/-- Check whether any of the next powers of n modulo r returns to 1.
At entry, a is the previous power reduced modulo r. -/
def returnsToOne (n r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, a =>
    let next := (a * n) % r
    next == 1 || returnsToOne n r fuel next

/-- Only the first 4·len(n)² powers are needed for the admissibility threshold. -/
def admissibleTest (n r : ℕ) : Bool :=
  decide (1 < Nat.gcd n r) || !(returnsToOne n r (degreeBound n) 1)

theorem admissibleTest_spec (n r : ℕ) (hr : 1 < r) :
    admissibleTest n r = true ↔ IsAdmissible n r := by
      have returns (fuel a : ℕ) : returnsToOne n r fuel a = true ↔
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ fuel ∧ (a * n^j) % r = 1 := by
        induction fuel generalizing a with
        | zero => simp [returnsToOne]
        | succ fuel ih =>
          rw [returnsToOne, Bool.or_eq_true, beq_iff_eq, ih]
          constructor
          · rintro (h | ⟨j, hj₁, hj₂, h⟩)
            · exact ⟨1, le_rfl, Nat.succ_le_succ (Nat.zero_le _), by simpa using h⟩
            · refine ⟨j+1, by omega, by omega, ?_⟩
              simpa only [Nat.mod_mul_mod, mul_assoc, ← pow_succ'] using h
          · rintro ⟨j, hj₁, hj₂, h⟩
            by_cases he : j = 1
            · exact Or.inl (by simpa [he] using h)
            · have hsub : j = (j-1)+1 := by omega
              refine Or.inr ⟨j-1, by omega, by omega, ?_⟩
              rw [Nat.mod_mul_mod, mul_assoc, ← pow_succ', ← hsub]
              exact h
      rw [isAdmissible_iff]
      have hg := Nat.gcd_pos_of_pos_right n (show 0<r by omega)
      unfold admissibleTest
      by_cases hg1 : 1 < Nat.gcd n r
      · simp [hg1]
      · have hcop : n.Coprime r := show n.gcd r = 1 by omega
        let u := ZMod.unitOfCoprime n hcop
        have hpos : 0 < orderOf u := by
          letI : NeZero r := ⟨by omega⟩
          exact orderOf_pos u
        have horder (j : ℕ) : n^j % r = 1 ↔ orderOf u ∣ j := by
          rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
          change (n^j % r = 1) ↔ (↑(ZMod.unitOfCoprime n hcop) : ZMod r)^j = 1
          rw [ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod r),
            ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
        have htest : returnsToOne n r (degreeBound n) 1 = true ↔ orderOf u ≤ degreeBound n := by
          rw [returns]
          simp only [one_mul, horder]
          exact ⟨fun ⟨j, hj₁, hj₂, hj₃⟩ ↦ (Nat.le_of_dvd hj₁ hj₃).trans hj₂,
            fun h ↦ ⟨orderOf u, hpos, h, dvd_rfl⟩⟩
        simp only [hg1, decide_false, Bool.false_or, false_or]
        have htest' : (!returnsToOne n r (degreeBound n) 1) = true ↔
            ¬ returnsToOne n r (degreeBound n) 1 = true := by
          cases returnsToOne n r (degreeBound n) 1 <;> simp
        rw [htest', htest, not_le]
        exact ⟨fun h ↦ ⟨hcop, h⟩, fun ⟨_, h⟩ ↦ h⟩

def scanAdmissible (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r => if admissibleTest n r then r else scanAdmissible n fuel (r + 1)

def aksAdmissibleR (n : ℕ) : ℕ := scanAdmissible n (n - 1) 2

theorem aksAdmissibleR_spec (n : ℕ) (hn : 1 < n) :
    1 < aksAdmissibleR n ∧ aksAdmissibleR n ≤ n ∧
      IsAdmissible n (aksAdmissibleR n) ∧
      ∀ r : ℕ, 1 < r → IsAdmissible n r → aksAdmissibleR n ≤ r := by
        have scan_spec (fuel start : ℕ) :
            (∃ r, start ≤ r ∧ r < start + fuel ∧ admissibleTest n r = true) →
            start ≤ scanAdmissible n fuel start ∧ scanAdmissible n fuel start < start + fuel ∧
              admissibleTest n (scanAdmissible n fuel start) = true ∧
                ∀ r, start ≤ r → admissibleTest n r = true → scanAdmissible n fuel start ≤ r := by
          induction fuel generalizing start with
          | zero =>
            rintro ⟨r, h₁, h₂, _⟩
            omega
          | succ fuel ih =>
            intro hex
            by_cases hs : admissibleTest n start = true
            · rw [scanAdmissible, if_pos hs]
              exact ⟨le_rfl, by omega, hs, fun r h _ ↦ h⟩
            · rw [scanAdmissible, if_neg hs]
              obtain ⟨r, h₁, h₂, h₃⟩ := hex
              have hne : r ≠ start := fun h ↦ hs (h ▸ h₃)
              obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ :=
                ih (start+1) ⟨r, by omega, by omega, h₃⟩
              refine ⟨by omega, by omega, hr₃, ?_⟩
              intro t ht htest
              have hne' : t ≠ start := fun h ↦ hs (h ▸ htest)
              exact hr₄ t (by omega) htest
        have hnn : admissibleTest n n = true :=
          (admissibleTest_spec n n hn).mpr ((isAdmissible_iff n n).mpr
            (Or.inl (by simpa using hn)))
        obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := scan_spec (n-1) 2 ⟨n, by omega, by omega, hnn⟩
        unfold aksAdmissibleR
        refine ⟨hr₁, by omega, (admissibleTest_spec _ _ hr₁).mp hr₃, ?_⟩
        intro r hr h
        exact hr₄ r hr ((admissibleTest_spec _ _ hr).mpr h)

/-- Step 1 uses the same finite exponent scan as the preceding perfect-power exercise. -/
def perfectPowerTest (n : ℕ) : Bool :=
  decide (∃ b ∈ Nat.perfectPowerExponentRange n, Nat.isPerfectPowerExponent n b = true)

theorem perfectPowerTest_spec (n : ℕ) :
    perfectPowerTest n = true ↔ Nat.IsPerfectPower n := by
  rw [perfectPowerTest, decide_eq_true_eq, Nat.isPerfectPower_iff_exists_exponent]
  simp only [Nat.isPerfectPowerExponent, beq_iff_eq]

/-- The six branches of Figure 21.1. Quotient equality specifies the exact
polynomial test, with its concrete RAM implementation stated separately. -/
noncomputable def aks (n : ℕ) : Bool := by
  classical
  exact if perfectPowerTest n then false
    else
      let r := aksAdmissibleR n
      if r = n then true
      else if Nat.gcd n r > 1 then false
      else decide (∀ j ∈ Finset.Icc 1 (aksLoopBound n r), aksCongruence n r j)

/-- Verdict specification of Algorithm AKS, step 3 branch: if `n` is not a perfect power and the
selected value `r = aksAdmissibleR n` equals `n`, then `aks n` returns `true`. -/
theorem aks_eq_true_of_eq (n : ℕ) (hpow : ¬ Nat.IsPerfectPower n) (hr : aksAdmissibleR n = n) :
    aks n = true := by
  have htest : perfectPowerTest n = false := by
    cases h : perfectPowerTest n
    · rfl
    · exact (hpow ((perfectPowerTest_spec n).mp h)).elim
  simp [aks, htest, hr]

/-- Verdict specification of Algorithm AKS, step-4 branch: if `n` is not a perfect power and the
selected value `r = aksAdmissibleR n` satisfies `gcd(n, r) > 1`, then `aks n` returns `false`. -/
theorem aks_eq_false_of_gcd (n : ℕ) (hpow : ¬ Nat.IsPerfectPower n) (hr : aksAdmissibleR n ≠ n)
    (hgcd : Nat.gcd n (aksAdmissibleR n) > 1) : aks n = false := by
  have htest : perfectPowerTest n = false := by
    cases h : perfectPowerTest n
    · rfl
    · exact (hpow ((perfectPowerTest_spec n).mp h)).elim
  simp [aks, htest, hr, hgcd]

/-- The full verdict characterization of Algorithm AKS in the source's input regime `n > 1`: for
`2 ≤ n`, `aks n = true` if and only if the output is produced by step 3 or step 6. That is, `n` is
not a perfect power, and either the selected `r = aksAdmissibleR n` equals `n`, or `gcd(n, r) = 1`
and every `j = 1, …, 2·len(n)·⌊r^(1/2)⌋ + 1` satisfies the congruence `aksCongruence n r j` in
`ZMod n[X] ⧸ (X^r − 1)`. This exposes the source's Fig. 21.1 branches as a single characterization
for `simp`/`rw` use. -/
theorem aks_eq_true_iff {n : ℕ} (hn : 2 ≤ n) :
    aks n = true ↔
      ¬ Nat.IsPerfectPower n ∧
        (aksAdmissibleR n = n ∨
          (Nat.gcd n (aksAdmissibleR n) = 1 ∧
            ∀ j ∈ Finset.Icc 1 (aksLoopBound n (aksAdmissibleR n)),
              aksCongruence n (aksAdmissibleR n) j)) := by
  have hr := (aksAdmissibleR_spec n hn).1
  have hpos := Nat.gcd_pos_of_pos_right n (show 0 < aksAdmissibleR n by omega)
  cases htest : perfectPowerTest n
  · have hpow : ¬ Nat.IsPerfectPower n := by
      intro h
      have h' := (perfectPowerTest_spec n).mpr h
      simp [htest] at h'
    by_cases heq : aksAdmissibleR n = n
    · simp [aks, htest, hpow, heq]
    · by_cases hgcd : 1 < n.gcd (aksAdmissibleR n)
      · have hne : n.gcd (aksAdmissibleR n) ≠ 1 := ne_of_gt hgcd
        simp [aks, htest, hpow, heq, hgcd, hne]
      · have hgcd1 : n.gcd (aksAdmissibleR n) = 1 := by omega
        simp [aks, htest, hpow, heq, hgcd1]
  · have hpow := (perfectPowerTest_spec n).mp htest
    simp [aks, htest, hpow]

/-- Verdict specification of Algorithm AKS, falsity side: for `2 ≤ n`, `aks n = false` if and only
if `n` is a perfect power, or the selected `r = aksAdmissibleR n` is neither `n` nor coprime with
`n` (i.e. `gcd(n, r) > 1`), or some `j = 1, …, 2·len(n)·⌊r^(1/2)⌋ + 1` fails the congruence
`aksCongruence n r j`. This is the companion of `aks_eq_true_iff`, used by the composite-input
correctness theorem. -/
theorem aks_eq_false_iff {n : ℕ} (hn : 2 ≤ n) :
    aks n = false ↔
      Nat.IsPerfectPower n ∨
        (aksAdmissibleR n ≠ n ∧ Nat.gcd n (aksAdmissibleR n) > 1) ∨
          (aksAdmissibleR n ≠ n ∧ Nat.gcd n (aksAdmissibleR n) = 1 ∧
            ¬ ∀ j ∈ Finset.Icc 1 (aksLoopBound n (aksAdmissibleR n)),
                aksCongruence n (aksAdmissibleR n) j) := by
  have hr := (aksAdmissibleR_spec n hn).1
  have hpos := Nat.gcd_pos_of_pos_right n (show 0 < aksAdmissibleR n by omega)
  rw [Bool.eq_false_iff, ne_eq, aks_eq_true_iff hn]
  by_cases hpow : Nat.IsPerfectPower n
  · simp [hpow]
  · by_cases heq : aksAdmissibleR n = n
    · simp [hpow, heq]
    · by_cases hgcd : 1 < n.gcd (aksAdmissibleR n)
      · have hne : n.gcd (aksAdmissibleR n) ≠ 1 := ne_of_gt hgcd
        simp [hpow, heq, hgcd, hne]
      · have hgcd1 : n.gcd (aksAdmissibleR n) = 1 := by omega
        simp [hpow, heq, hgcd1]

end AKS

end
