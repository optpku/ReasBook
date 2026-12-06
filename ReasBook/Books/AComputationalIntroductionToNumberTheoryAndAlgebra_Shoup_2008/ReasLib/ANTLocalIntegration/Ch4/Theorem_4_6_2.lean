/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2_EEAThreshold
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_2_ErrorTerm
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2_EEAThreshold
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_2_1
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Theorem 4.6.2 (printed Theorem 4.9): rational reconstruction via the EEA

The first row whose remainder is at most the numerator bound supplies a positive
denominator magnitude no larger than that of any competing solution. If the modulus
exceeds twice the product of the numerator and denominator bounds, every competing
solution is a nonzero integral multiple of the selected row.

The source theorem uses the complete Euclidean trace, including its terminal zero row.
The `ReconstructionState` wrappers keep the hypotheses of the existing table interface.
-/


public section

namespace RationalReconstruction

variable {n b : ℕ}

open ANTLocal.Euclid

private def shifted (a b : ℕ) (x : Row) : Row :=
  ⟨x.r, x.t, x.s - (a / b : ℕ) * x.t⟩

private theorem row_zero (a b : ℕ) : row a b 0 = ⟨a, 1, 0⟩ := by
  unfold row
  rw [trace.eq_def a b]
  split <;> rfl

private theorem row_shift (a b i : ℕ) (hb : b ≠ 0) :
    row a b (i+1) = shifted a b (row b (a % b) i) := by
  unfold row
  rw [trace.eq_def a b]
  simp only [hb, ↓reduceDIte]
  change ((trace b (a % b)).map (shifted a b)).getD i ⟨0, 0, 0⟩ = _
  let z : Row := ⟨0, 0, 0⟩
  have hz : shifted a b z = z := by simp [shifted, z]
  rw [show (⟨0, 0, 0⟩ : Row) = shifted a b z from hz.symm, List.getD_map, hz]

private theorem row_one (a b : ℕ) : row a b 1 = ⟨b, 0, 1⟩ := by
  by_cases hb : b = 0
  · subst b
    unfold row
    rw [trace]
    rfl
  · rw [row_shift a b 0 hb, row_zero]
    simp [shifted]

private theorem trace_length_ge (a b : ℕ) : 2 ≤ (trace a b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · simp [trace, hb]
    · rw [trace.eq_def a b]
      simp only [hb, ↓reduceDIte, List.length_cons, List.length_map]
      have h := ih (a % b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)) b
      omega

private theorem trace_stop_and_pos (a b : ℕ) (ha : 0 < a) :
    r a b (divisions a b + 1) = 0 ∧ ∀ i ≤ divisions a b, 0 < r a b i := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      have hdiv : divisions a 0 = 0 := by simp [divisions, trace]
      rw [hdiv]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simp [r, row_one]
      · have hzero : i = 0 := by omega
        simpa [hzero, r, row_zero] using ha
    · have hdiv : divisions a b = divisions b (a%b) + 1 := by
        unfold divisions
        rw [trace.eq_def a b]
        simp only [hb, ↓reduceDIte, List.length_cons, List.length_map]
        have hlen := trace_length_ge b (a%b)
        omega
      obtain ⟨hstop, hpos⟩ := ih (a%b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)) b (Nat.pos_of_ne_zero hb)
      rw [hdiv]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simp only [r, row_shift _ _ _ hb, shifted] at *
        exact hstop
      · cases i with
        | zero => simpa [r, row_zero] using ha
        | succ j =>
          simpa only [r, row_shift _ _ _ hb, shifted] using hpos j (by omega)

private def next (x y : Row) : Row :=
  ⟨x.r % y.r, x.s - (x.r / y.r : ℕ) * y.s, x.t - (x.r / y.r : ℕ) * y.t⟩

private theorem shifted_next (a b : ℕ) (x y : Row) :
    shifted a b (next x y) = next (shifted a b x) (shifted a b y) := by
  simp only [shifted, next]
  congr 1
  ring

private theorem row_recur (a b i : ℕ) (hpos : 0 < r a b (i+1)) :
    row a b (i+2) = next (row a b i) (row a b (i+1)) := by
  induction b using Nat.strong_induction_on generalizing a i with
  | h b ih =>
    have hb : b ≠ 0 := by
      intro h
      subst b
      cases i <;> simp [r, row, trace] at hpos
    cases i with
    | zero =>
      rw [show 0+2 = 1+1 by omega, row_shift a b 1 hb]
      simp [row_zero, row_one, next, shifted]
    | succ i =>
      have hc : 0 < r b (a%b) (i+1) := by
        simpa only [r, row_shift _ _ _ hb, shifted] using hpos
      rw [row_shift _ _ _ hb, row_shift _ _ _ hb, row_shift _ _ _ hb]
      rw [ih (a%b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)) b i hc, shifted_next]

private theorem trace_agrees {a b : ℕ} {hab : b ≤ a} (A : EuclidSequence.EuclidSequenceData a b hab)
    (ha : 0 < a) :
    let C := EuclidSequence.Coeffs.ofSequence A
    A.stepCount = divisions a b ∧
      ∀ i ≤ divisions a b + 1,
        (row a b i).r = A.r i ∧ (row a b i).s = C.s i ∧ (row a b i).t = C.t i := by
  dsimp only
  let C := EuclidSequence.Coeffs.ofSequence A
  have hq (i : ℕ) : C.q (i+1) = (A.r i / A.r (i+1) : ℕ) := by
    rw [C.q_eq, A.q_def, A.r_def]
    rfl
  have hmatch (i : ℕ) (hi : i ≤ min (divisions a b) A.stepCount + 1) :
      (row a b i).r = A.r i ∧ (row a b i).s = C.s i ∧ (row a b i).t = C.t i := by
    induction i using Nat.twoStepInduction with
    | zero => simp [row_zero, A.r_zero, C.s_zero, C.t_zero]
    | one => simp [row_one, A.r_one, C.s_one, C.t_one]
    | more i ih₀ ih₁ =>
      obtain ⟨h₀, hs₀, ht₀⟩ := ih₀ (by omega)
      obtain ⟨h₁, hs₁, ht₁⟩ := ih₁ (by omega)
      have hpos : 0 < r a b (i+1) := by
        change 0 < (row a b (i+1)).r
        rw [h₁]
        exact A.remainder_pos ha (i+1) (by omega)
      have hne : EuclidSequence.remainder a b (i+1) ≠ 0 := by
        rw [← A.r_def]
        exact A.minimal i (by omega)
      have hrem : A.r (i+2) = A.r i % A.r (i+1) := by
        rw [A.r_def]
        exact EuclidSequence.remainder_succ_of_nonzero hne
      rw [row_recur a b i hpos]
      simp only [next, C.s_recur, C.t_recur, hq, h₀, h₁, hs₀, ht₀, hs₁, ht₁, hrem,
        mul_comm, true_and]
  have hc : A.stepCount = divisions a b := by
    obtain ⟨hstop, hpos⟩ := trace_stop_and_pos a b ha
    rcases lt_trichotomy A.stepCount (divisions a b) with hlt | he | hgt
    · have h := (hmatch (A.stepCount+1) (by omega)).1
      rw [A.stop] at h
      have hp := hpos (A.stepCount+1) (by omega)
      change 0 < (row a b (A.stepCount+1)).r at hp
      omega
    · exact he
    · have h := (hmatch (divisions a b + 1) (by omega)).1
      change (row a b (divisions a b+1)).r = 0 at hstop
      rw [hstop] at h
      have hp := A.remainder_pos ha (divisions a b+1) (by omega)
      omega
  exact ⟨hc, fun i hi ↦ hmatch i (by omega)⟩

private theorem natAbs_add_of_mul_nonneg (x y : ℤ) (h : 0 ≤ x*y) :
    (x+y).natAbs = x.natAbs + y.natAbs := by
  have ha : |x+y| = |x| + |y| := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hy := nonpos_of_mul_nonneg_right h hx
      rw [abs_of_nonpos (add_nonpos hx.le hy), abs_of_nonpos hx.le, abs_of_nonpos hy]
      ring
    · subst x
      simp
    · have hy := nonneg_of_mul_nonneg_right h hx
      rw [abs_of_nonneg (add_nonneg hx.le hy), abs_of_nonneg hx.le, abs_of_nonneg hy]
  simpa only [Int.abs_eq_natAbs, ← Int.natCast_add, Int.natCast_inj] using ha

private theorem reconstruction_from_pair (a b R T : ℕ) (p c : Row)
    (r s t : ℤ) (hR₀ : R < p.r) (hR₁ : c.r ≤ R)
    (hp : (p.r : ℤ) = a * p.s + b * p.t) (hc : (c.r : ℤ) = a * c.s + b * c.t)
    (hBezout : r = a * s + b * t) (hr : r.natAbs ≤ R)
    (ht₀ : 0 < t.natAbs) (ht₁ : t.natAbs ≤ T) (hsgn : p.t * c.t ≤ 0)
    (hdet : (p.s * c.t - p.t * c.s)^2 = 1) :
    c.t.natAbs ≤ T ∧
      (2 * R * T < a → ∃ q : ℤ, q ≠ 0 ∧ r = (c.r : ℤ) * q ∧ s = c.s*q ∧ t = c.t*q) := by
  let e := p.s*c.t - p.t*c.s
  let μ := e*(p.s*t - p.t*s)
  let ν := e*(c.t*s - c.s*t)
  have he : e*e = 1 := by simpa only [e, pow_two] using hdet
  have hs : c.s*μ + p.s*ν = s := by
    calc
      _ = (e*e)*s := by dsimp [e, μ, ν]; ring
      _ = _ := by rw [he, one_mul]
  have ht : c.t*μ + p.t*ν = t := by
    calc
      _ = (e*e)*t := by dsimp [e, μ, ν]; ring
      _ = _ := by rw [he, one_mul]
  have hrow : (c.r : ℤ)*μ + (p.r : ℤ)*ν = r := by
    rw [hp, hc, hBezout, ← hs, ← ht]
    ring
  have habs : c.t.natAbs ≤ t.natAbs := by
    by_cases hν : ν = 0
    · have hμ : μ ≠ 0 := by
        intro hμ
        simp [hν, hμ] at ht
        omega
      calc
        _ ≤ c.t.natAbs * μ.natAbs := Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hμ)
        _ = _ := by rw [← Int.natAbs_mul, ← ht, hν, mul_zero, add_zero]
    · by_cases hμν : μ*ν < 0
      · have hμ : μ ≠ 0 := by
          intro hμ
          simp [hμ] at hμν
        have hsame : 0 ≤ (c.t*μ)*(p.t*ν) := by
          rw [show (c.t*μ)*(p.t*ν) = (p.t*c.t)*(μ*ν) by ring]
          exact mul_nonneg_of_nonpos_of_nonpos hsgn hμν.le
        have hsum : t.natAbs = c.t.natAbs * μ.natAbs + p.t.natAbs * ν.natAbs := by
          rw [← ht, natAbs_add_of_mul_nonneg _ _ hsame]
          simp only [Int.natAbs_mul]
        rw [hsum]
        exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hμ)).trans (Nat.le_add_right _ _)
      · have hsame : 0 ≤ ((c.r : ℤ)*μ)*((p.r : ℤ)*ν) := by
          rw [show ((c.r : ℤ)*μ)*((p.r : ℤ)*ν) = ((c.r : ℤ)*(p.r : ℤ))*(μ*ν) by ring]
          exact mul_nonneg (by positivity) (le_of_not_gt hμν)
        have hsum : r.natAbs = c.r * μ.natAbs + p.r * ν.natAbs := by
          rw [← hrow, natAbs_add_of_mul_nonneg _ _ hsame]
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
        have hlower := Nat.le_mul_of_pos_right p.r (Int.natAbs_pos.mpr hν)
        omega
  have htBound := habs.trans ht₁
  refine ⟨htBound, fun hbig ↦ ?_⟩
  have hSmall : (r*c.t - (c.r : ℤ)*t).natAbs < a := by
    calc
      _ ≤ (r*c.t).natAbs + ((c.r : ℤ)*t).natAbs := Int.natAbs_sub_le _ _
      _ ≤ R*T + R*T := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul hr htBound) (Nat.mul_le_mul hR₁ ht₁)
      _ = 2*R*T := by ring
      _ < _ := hbig
  have hCross : r*c.t - (c.r : ℤ)*t = (a : ℤ)*(c.t*s - c.s*t) := by
    rw [hBezout, hc]
    ring
  rw [hCross, Int.natAbs_mul, Int.natAbs_natCast] at hSmall
  have hzero : c.t*s - c.s*t = 0 := by
    by_contra hn
    exact (not_le_of_gt hSmall) (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn))
  have hν : ν = 0 := by simp [ν, hzero]
  rw [hν, mul_zero, add_zero] at hs ht hrow
  refine ⟨μ, ?_, hrow.symm, hs.symm, ht.symm⟩
  intro hμ
  simp [hμ] at ht
  omega

private theorem reconstruction_at_row (n b R T : ℕ) (hb : b ≤ n) (hn : 0 < n)
    (i : ℕ) (hi : i ≤ divisions n b) (hPrev : R < r n b i) (hCur : r n b (i+1) ≤ R)
    (x y z : ℤ) (hBezout : x = (n : ℤ)*y + (b : ℤ)*z)
    (hx : x.natAbs ≤ R) (hz : 0 < z.natAbs) (hT : z.natAbs ≤ T) :
    let c := row n b (i+1)
    0 < c.t.natAbs ∧ c.t.natAbs ≤ T ∧
      (2*R*T < n → ∃ q : ℤ, q ≠ 0 ∧ x = (c.r : ℤ)*q ∧ y = c.s*q ∧ z = c.t*q) := by
  dsimp only
  have hStop : ∃ l, EuclidSequence.remainder n b (l+2) = 0 := by
    by_cases h : b = 0
    · subst b
      exact ⟨0, rfl⟩
    · exact EuclidSequence.remainder_two_zero_nonempty (Nat.pos_of_ne_zero h) hb
  let A := EuclidSequence.ofNat n b hb hStop
  let C := EuclidSequence.Coeffs.ofSequence A
  obtain ⟨hCount, hTrace⟩ := trace_agrees A hn
  have hi' : i ≤ A.stepCount := by omega
  obtain ⟨_, hpS, hpT⟩ := hTrace i (by omega)
  obtain ⟨_, hcS, hcT⟩ := hTrace (i+1) (by omega)
  have hdet : (((row n b i).s * (row n b (i+1)).t) - (row n b i).t*(row n b (i+1)).s)^2 = 1 := by
    rw [hpS, hpT, hcS, hcT, C.det_alt i hi', ← pow_mul, Nat.mul_comm i 2, pow_mul]
    simp
  have hsgn : (row n b i).t * (row n b (i+1)).t ≤ 0 := by
    rw [hpT, hcT]
    exact C.t_mul_nonpos i hi'
  have hTpos (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j ≤ A.stepCount+1) :
      0 < (C.t j).natAbs := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst j
        simpa only [C.t_one, Int.natAbs_one] using (Nat.zero_lt_succ 0)
      · exact (ih (by omega) (by omega)).trans_le (C.t_abs_le j (by omega))
  have hp := (trace_bezout n b hb i (by omega)).symm
  have hc := (trace_bezout n b hb (i+1) (by omega)).symm
  refine ⟨?_, reconstruction_from_pair n b R T (row n b i) (row n b (i+1))
    x y z hPrev hCur hp hc hBezout hx hz hT hsgn hdet⟩
  rw [hcT]
  exact hTpos (i+1) (by omega) (by omega)

private theorem reconstruction_for_table (S : ReconstructionState n b) (hS : IsEeaTable S)
    {x y z R T : ℤ} {j : ℕ}
    (hTpos : 0 < T) (hj : IsEeaThreshold S R j)
    (hBezout : x = (n : ℤ)*y + (b : ℤ)*z)
    (hx : x.natAbs ≤ R) (hz : 0 < z.natAbs) (hT : z.natAbs ≤ T) :
    0 < (S.t j).natAbs ∧ (S.t j).natAbs ≤ T ∧
      (2*R*T < (n : ℤ) →
        ∃ q : ℤ, q ≠ 0 ∧ x = S.r j*q ∧ y = S.s j*q ∧ z = S.t j*q) := by
  have hj' := hj.index
  change 1 ≤ j ∧ j ≤ divisions n b + 1 ∧ _ at hj'
  cases j with
  | zero => omega
  | succ i =>
    have hp := hS i
    have hc := hS (i+1)
    have hR : (R.natAbs : ℤ) = R := Int.natAbs_of_nonneg hj.rStar_pos
    have hT' : (T.natAbs : ℤ) = T := Int.natAbs_of_nonneg hTpos.le
    have hpBound : R.natAbs < r n b i := by
      have h := hj.minimal i (by omega)
      rw [hp.1, ← hR] at h
      exact_mod_cast h
    have hcBound : r n b (i+1) ≤ R.natAbs := by
      have h := hj.le
      rw [hc.1, ← hR] at h
      exact_mod_cast h
    have hx' : x.natAbs ≤ R.natAbs := by
      rw [← hR] at hx
      exact_mod_cast hx
    have hz' : z.natAbs ≤ T.natAbs := by
      rw [← hT'] at hT
      exact_mod_cast hT
    obtain ⟨hp', hbound, hrec⟩ := reconstruction_at_row n b R.natAbs T.natAbs
      S.hb_lt.le (by have := S.hb_lt; omega) i (by omega) hpBound hcBound x y z
      hBezout hx' hz hz'
    rw [hc.1, hc.2.1, hc.2.2, ← hT']
    refine ⟨hp', by exact_mod_cast hbound, fun hbig ↦ ?_⟩
    rw [hT'] at hbig
    have hb : 2*R.natAbs*T.natAbs < n := by
      apply Int.ofNat_lt.mp
      simpa only [Int.natCast_mul, Nat.cast_ofNat, hR, hT'] using hbig
    exact hrec hb

/-- Companion of clause (1) (source Theorem 4.9): the by-product denominator is nonzero,
`0 < |t'|`. Unlabeled companion API for `tDenomBound`. The carrier supplies `S.hb_pos : 0 < b`
and `S.hb_lt : b < n`. -/
theorem tDenomBound_pos (S : ReconstructionState n b) (hS : IsEeaTable S)
    {r s t rStar tStar : ℤ} {j : ℕ}
    (htStar : 0 < tStar) (hj : IsEeaThreshold S rStar j)
    (h_bezout : r = (n : ℤ) * s + (b : ℤ) * t) (hr : r.natAbs ≤ rStar)
    (ht_pos : 0 < t.natAbs) (ht : t.natAbs ≤ tStar) :
    0 < (S.t j).natAbs :=
  (reconstruction_for_table S hS htStar hj h_bezout hr ht_pos ht).1

/-- Companion of clause (1) (source Theorem 4.9): the by-product denominator bound `|t'| ≤ t*`.
Unlabeled companion API for `tDenomBound`; it does not use the size condition `n > 2 r* t*`. -/
theorem tDenomBound_le (S : ReconstructionState n b) (hS : IsEeaTable S)
    {r s t rStar tStar : ℤ} {j : ℕ}
    (htStar : 0 < tStar) (hj : IsEeaThreshold S rStar j)
    (h_bezout : r = (n : ℤ) * s + (b : ℤ) * t) (hr : r.natAbs ≤ rStar)
    (ht_pos : 0 < t.natAbs) (ht : t.natAbs ≤ tStar) :
    (S.t j).natAbs ≤ tStar :=
  (reconstruction_for_table S hS htStar hj h_bezout hr ht_pos ht).2.1

/-- Theorem 4.6.2 (1) (source Theorem 4.9, Rational reconstruction): the by-product denominator
bound `0 < |t'| ≤ t*`, combining the companions `tDenomBound_pos` and `tDenomBound_le`. Let `S` be
the EEA table for input `(n, b)` (`hS : IsEeaTable S`), let `j` be the source's smallest index with
`r j ≤ r*` (`hj : IsEeaThreshold S rStar j`), and let `r, s, t ∈ ℤ` satisfy `r = n s + b t`,
`|r| ≤ r*`, and `0 < |t| ≤ t*`. The read-off `t' = t j` is the third component of
`byProducts S j`. The source side
conditions `0 ≤ r*` and `r* < n` are supplied by `hj`; the input bounds `0 < b < n` are the fields
`S.hb_pos` and `S.hb_lt` of the table carrier. -/
theorem tDenomBound (S : ReconstructionState n b) (hS : IsEeaTable S)
    {r s t rStar tStar : ℤ} {j : ℕ}
    (htStar : 0 < tStar) (hj : IsEeaThreshold S rStar j)
    (h_bezout : r = (n : ℤ) * s + (b : ℤ) * t) (hr : r.natAbs ≤ rStar)
    (ht_pos : 0 < t.natAbs) (ht : t.natAbs ≤ tStar) :
    0 < (S.t j).natAbs ∧ (S.t j).natAbs ≤ tStar :=
  let h := reconstruction_for_table S hS htStar hj h_bezout hr ht_pos ht
  ⟨h.1, h.2.1⟩

/-- Theorem 4.6.2 (2) (source Theorem 4.9, Rational reconstruction): rational reconstruction.
Let `S` be the EEA table for input `(n, b)` (`hS : IsEeaTable S`), let `j` be the source's
smallest index with `r j ≤ r*` (`hj : IsEeaThreshold S rStar j`), and let `r, s, t ∈ ℤ` satisfy
the table identity `r = n * s + b * t`, the bounds `|r| ≤ r*` and `0 < |t| ≤ t*`, and the size
condition `n > 2 r* t*`, recorded on the integers as `2 * rStar * tStar < (n : ℤ)`. Then
`(r, s, t)` is a common non-zero integer multiple of the by-product
`(r j, s j, t j) = byProducts S j`: there is `q ≠ 0` with `r = r' q`, `s = s' q`, and `t = t' q`.
The input bounds `0 < b < n` are the fields `S.hb_pos` and `S.hb_lt`; the side
conditions `0 ≤ r*` and `r* < n` are supplied by `hj`. -/
theorem reconstruction (S : ReconstructionState n b) (hS : IsEeaTable S)
    {r s t rStar tStar : ℤ} {j : ℕ}
    (htStar : 0 < tStar) (hj : IsEeaThreshold S rStar j)
    (h_bezout : r = (n : ℤ) * s + (b : ℤ) * t)
    (hr : r.natAbs ≤ rStar) (ht_pos : 0 < t.natAbs) (ht : t.natAbs ≤ tStar)
    (hbig : 2 * rStar * tStar < (n : ℤ)) :
    ∃ q : ℤ, q ≠ 0 ∧ r = S.r j * q ∧ s = S.s j * q ∧ t = S.t j * q :=
  (reconstruction_for_table S hS htStar hj h_bezout hr ht_pos ht).2.2 hbig


/-- The first threshold row for the source's weak inequality. -/
def sourceReconstructionIndex (n b rStar : ℕ) : ℕ :=
  (ANTLocal.Euclid.trace n b).findIdx (fun row ↦ decide (row.r ≤ rStar))

/-- The full source result, including b=0 and the terminal row at rStar=0. -/
theorem source_rational_reconstruction (n b rStar tStar : ℕ)
    (hb : b < n) (hR : rStar < n) (hT : 0 < tStar)
    (r s t : ℤ) (hBezout : r = (n : ℤ) * s + (b : ℤ) * t)
    (hr : r.natAbs ≤ rStar) (ht : 0 < t.natAbs ∧ t.natAbs ≤ tStar) :
    let j := sourceReconstructionIndex n b rStar
    let row := ANTLocal.Euclid.row n b j
    1 ≤ j ∧ j ≤ ANTLocal.Euclid.divisions n b + 1 ∧ row.r ≤ rStar ∧
      (∀ i < j, rStar < ANTLocal.Euclid.r n b i) ∧
      0 < row.t.natAbs ∧ row.t.natAbs ≤ tStar ∧
      (2 * rStar * tStar < n →
        ∃ q : ℤ, q ≠ 0 ∧ r = (row.r : ℤ) * q ∧ s = row.s * q ∧ t = row.t * q) := by
  dsimp only
  have hn : 0 < n := by omega
  let j := sourceReconstructionIndex n b rStar
  let p : Row → Bool := fun a ↦ decide (a.r ≤ rStar)
  let a := trace n b
  have hLen : a.length = divisions n b+2 := by
    have h := trace_length_ge n b
    unfold divisions
    dsimp [a]
    omega
  have hEnd := (trace_stop_and_pos n b hn).1
  have hLast : divisions n b + 1 < a.length := by omega
  have hWitness : ∃ x ∈ a, p x := by
    refine ⟨a[divisions n b + 1], List.getElem_mem hLast, ?_⟩
    have hEq : row n b (divisions n b+1) = a[divisions n b+1] := by
      unfold row
      exact List.getD_eq_getElem _ _ hLast
    rw [← hEq]
    change decide (ANTLocal.Euclid.r n b (divisions n b + 1) ≤ rStar) = true
    simp [hEnd]
  have hJ : j < a.length := List.findIdx_lt_length_of_exists hWitness
  have hFirst : (row n b j).r ≤ rStar := by
    have h := List.findIdx_getElem (p := p) (w := hJ)
    have hEq : row n b j = a[j] := by
      unfold row
      exact List.getD_eq_getElem _ _ hJ
    change p a[j] at h
    rw [← hEq] at h
    simpa [p] using h
  have hMin (i : ℕ) (hi : i < j) : rStar < ANTLocal.Euclid.r n b i := by
    have h := List.not_of_lt_findIdx (p := p) (xs := a) hi
    have hEq : row n b i = a[i]'(hi.trans hJ) := by
      unfold row
      exact List.getD_eq_getElem _ _ (hi.trans hJ)
    change p (a[i]'(hi.trans hJ)) = false at h
    rw [← hEq] at h
    change rStar < (row n b i).r
    simpa [p] using h
  have hj₀ : 1 ≤ j := by
    by_contra hh
    have he : j = 0 := by omega
    rw [he, row_zero] at hFirst
    simp at hFirst
    omega
  have hj₁ : j ≤ divisions n b + 1 := by omega
  refine ⟨hj₀, hj₁, hFirst, hMin, ?_⟩
  have hj : j-1+1 = j := by omega
  have hrec := reconstruction_at_row n b rStar tStar hb.le hn (j-1) (by omega)
    (hMin (j-1) (by omega)) (by rw [hj]; exact hFirst) r s t hBezout hr ht.1 ht.2
  simpa only [hj] using hrec

end RationalReconstruction

end
