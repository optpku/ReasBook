/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-! # The Euclidean remainder sequence of Theorem 4.1.

For a ≥ b ≥ 0, r 0 = a and r 1 = b. The division at index n in
this module is numbered n+1 in the source. The run stops when the
next divisor is zero, and the remainder column is extended by zeros.
-/

@[expose] public section

namespace EuclidSequence

/-- The remainder column, extended by zeros after the algorithm stops. -/
def remainder (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n + 2 =>
    let divisor := remainder a b (n + 1)
    if divisor = 0 then 0 else remainder a b n % divisor

theorem remainder_succ_of_nonzero {a b n : ℕ} (h : remainder a b (n + 1) ≠ 0) :
    remainder a b (n + 2) = remainder a b n % remainder a b (n + 1) := by
  simp [remainder, h]

theorem remainder_succ_of_zero {a b n : ℕ} (h : remainder a b (n + 1) = 0) :
    remainder a b (n + 2) = 0 := by
  simp [remainder, h]

/-- The quotient column of the basic Euclidean algorithm on `(a, b)`: the source's `q (n + 1)`,
i.e. `r n / r (n + 1)`. This is computable concrete data. -/
def quotient (a b n : ℕ) : ℕ :=
  remainder a b n / remainder a b (n + 1)

/-- Termination of `remainder a b` for `b ≤ a`: after the first step
`r (n + 2) = r n % r (n + 1) < r (n + 1)` while the divisor stays positive, so the strictly
decreasing positive remainders cannot be infinite and some `r (n + 1)` vanishes. -/
theorem remainder_zero_nonempty {a b : ℕ} (hab : b ≤ a) :
    ∃ n, remainder a b (n + 1) = 0 :=
  by
    by_contra h
    push_neg at h
    have bound : ∀ n, remainder a b (n + 1) + n ≤ b := by
      intro n
      induction n with
      | zero => simp [remainder]
      | succ n ih =>
        change remainder a b (n + 2) + (n + 1) ≤ b
        rw [remainder_succ_of_nonzero (h n)]
        have hlt := Nat.mod_lt (remainder a b n) (Nat.pos_of_ne_zero (h n))
        omega
    have hb := bound (b + 1)
    omega

/-- Termination of `remainder a b` for positive `b ≤ a`, indexed by the first step: some
`r (n + 2)` with `n ≥ 0` vanishes. -/
theorem remainder_two_zero_nonempty {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    ∃ n, remainder a b (n + 2) = 0 :=
  by
    have hz : ∃ n, remainder a b (n + 1) = 0 := by
      by_contra h
      push_neg at h
      have bound : ∀ n, remainder a b (n + 1) + n ≤ b := by
        intro n
        induction n with
        | zero => simp [remainder]
        | succ n ih =>
          change remainder a b (n + 2) + (n + 1) ≤ b
          rw [remainder_succ_of_nonzero (h n)]
          have hlt := Nat.mod_lt (remainder a b n) (Nat.pos_of_ne_zero (h n))
          omega
      have hbound := bound (b + 1)
      omega
    obtain ⟨n, hn⟩ := hz
    cases n with
    | zero => simpa [remainder, hb.ne'] using hn
    | succ n => exact ⟨n, hn⟩

/-- The source's `λ` for the remainder column of `(a, b)`: `0` when `b = 0`, and otherwise the
number `1 + n` of the first division step with `remainder a b (n + 2) = 0`. -/
def stepCount (a b : ℕ) [Decidable (b = 0)] (hb : ∃ n, remainder a b (n + 2) = 0) : ℕ :=
  if b = 0 then 0 else 1 + Nat.find hb

/-- The defining property of `stepCount` in the positive case: for `0 < b`,
`remainder a b (stepCount + 1) = 0`. -/
theorem stepCount_spec {a b : ℕ} [Decidable (b = 0)] (hb : 0 < b)
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    remainder a b (stepCount a b hz + 1) = 0 :=
  by
    unfold stepCount
    rw [if_neg hb.ne']
    rw [show 1 + Nat.find hz + 1 = Nat.find hz + 2 by omega]
    exact Nat.find_spec hz

/-- The minimality property of `stepCount`: for `0 < b`, no earlier division step
`remainder a b (n + 1)` with `n < stepCount` vanishes. -/
theorem stepCount_min {a b : ℕ} [Decidable (b = 0)] (hb : 0 < b)
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    ∀ n < stepCount a b hz, remainder a b (n + 1) ≠ 0 :=
  by
    intro n hn
    cases n with
    | zero => simpa [remainder] using hb.ne'
    | succ n =>
      have hn' : n < Nat.find hz := by
        unfold stepCount at hn
        rw [if_neg hb.ne'] at hn
        omega
      exact Nat.find_min hz hn'

/-- `stepCount` vanishes exactly when `b = 0`, the source's convention `λ = 0` iff `b = 0`. -/
theorem stepCount_eq_zero_iff {a b : ℕ} [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    stepCount a b hz = 0 ↔ b = 0 :=
  by
    by_cases hb : b = 0
    · simp [stepCount, hb]
    simp [stepCount, hb]

/-- For positive `b` the number of divisions `stepCount` is positive, the source's `λ > 0`
otherwise. -/
theorem stepCount_pos {a b : ℕ} [Decidable (b = 0)] (hb : 0 < b)
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    0 < stepCount a b hz :=
  by
    simp [stepCount, hb.ne']

/-- `EuclidSequenceData a b` is the source's remainder sequence together with its quotient column
and its length `λ`: the concrete data owner for Theorem 4.1.1. The data `r`, `q` and `stepCount`
are computable, and the `Prop`-valued fields record the source's defining equations, strict
decrease, stop condition, minimality and gcd endpoint. -/
structure EuclidSequenceData (a b : ℕ) (hab : b ≤ a) where
  /-- The remainder column `r 0, r 1, …`. -/
  r : ℕ → ℕ
  /-- The quotient column; `q n` is the source's `q (n + 1)`. -/
  q : ℕ → ℕ
  /-- The source's `λ`: the number of Euclidean divisions, so that `r λ` is the last positive
  remainder and `r (λ + 1) = 0` for `b > 0`, while `stepCount = 0` when `b = 0`. -/
  stepCount : ℕ
  /-- Concrete remainder data: `r` is the computed remainder column. -/
  r_def : r = remainder a b
  /-- Concrete quotient data: `q` is the computed quotient column. -/
  q_def : q = quotient a b
  /-- Concrete length data: `stepCount` is `0` when `b = 0` and otherwise `1 + Nat.find` of the
  first vanishing division step, built from an explicit witness. -/
  stepCount_def : ∀ (hz : ∃ n, remainder a b (n + 2) = 0),
    stepCount = EuclidSequence.stepCount a b hz
  /-- The source's first equation `r 0 = a`. -/
  r_zero : r 0 = a
  /-- The source's second equation `r 1 = b`. -/
  r_one : r 1 = b
  /-- The source's step `r n = r (n + 1) * q n + r (n + 2)` for `n < λ`. -/
  division : ∀ n < stepCount, r n = r (n + 1) * q n + r (n + 2)
  /-- The source's condition `0 < r n`: all remainders up to `r λ` are positive. -/
  remainder_pos : 0 < a → ∀ n < stepCount + 1, 0 < r n
  /-- The source's condition `0 < r (i + 1) < r i` for the divisions actually performed: the
  nonzero remainders strictly decrease, `r n < r (n - 1)` for `1 ≤ n < stepCount`. -/
  remainder_lt : ∀ n, 1 ≤ n → n < stepCount → r n < r (n - 1)
  /-- The source's stop condition `r (λ + 1) = 0`. -/
  stop : r (stepCount + 1) = 0
  /-- `λ` is minimal: no earlier terminal remainder `r (n + 1)` with `n < λ` vanishes. -/
  minimal : ∀ n < stepCount, r (n + 1) ≠ 0

/-- The concrete Euclidean remainder sequence on `a ≥ b ≥ 0`, built from the computed remainder
and quotient columns and the concrete length `stepCount`; this is `structure` data, constructed
with real non-`Prop` content. -/
def ofNat (a b : ℕ) (h : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) : EuclidSequenceData a b h where
  r := remainder a b
  q := quotient a b
  stepCount := stepCount a b hz
  r_def := rfl
  q_def := rfl
  stepCount_def := by
    intro hz'
    by_cases hb : b = 0 <;> simp [stepCount, hb]
  r_zero := rfl
  r_one := rfl
  division := by
    intro n hn
    have hb : 0 < b := by
      by_contra h
      have hb0 : b = 0 := by omega
      simp [stepCount, hb0] at hn
    have hne := stepCount_min hb hz n hn
    rw [remainder_succ_of_nonzero hne]
    unfold quotient
    simpa [Nat.add_comm] using (Nat.mod_add_div (remainder a b n) (remainder a b (n + 1))).symm
  remainder_pos := by
    intro ha n hn
    cases n with
    | zero => exact ha
    | succ n =>
      have hn' : n < stepCount a b hz := by omega
      have hb : 0 < b := by
        by_contra h
        have hb0 : b = 0 := by omega
        simp [stepCount, hb0] at hn'
      exact Nat.pos_of_ne_zero (stepCount_min hb hz n hn')
  remainder_lt := by
    intro n hp hn
    have hb : 0 < b := by
      by_contra h
      have hb0 : b = 0 := by omega
      simp [stepCount, hb0] at hn
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        change b < a
        by_contra h
        have he : a = b := by omega
        have hne := stepCount_min hb hz 1 hn
        apply hne
        rw [remainder_succ_of_nonzero (n := 0) (show remainder a b (0 + 1) ≠ 0 from hb.ne')]
        change a % b = 0
        simp [he]
      | succ k =>
        have hne := stepCount_min hb hz k (by omega : k < stepCount a b hz)
        change remainder a b (k + 2) < remainder a b (k + 1)
        rw [remainder_succ_of_nonzero hne]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero hne)
  stop := by
    by_cases hb : b = 0
    · simp [stepCount, hb, remainder]
    · exact stepCount_spec (Nat.pos_of_ne_zero hb) hz
  minimal := by
    intro n hn
    have hb : 0 < b := by
      by_contra h
      have hb0 : b = 0 := by omega
      simp [stepCount, hb0] at hn
    exact stepCount_min hb hz n hn

namespace EuclidSequenceData

/-- Transport/uniqueness of the owner: any two remainder sequences on the same inputs have the
same remainder column and the same quotient column; the length agreement is a consequence. -/
theorem eq_rec {a b : ℕ} {hab : b ≤ a} (S T : EuclidSequenceData a b hab) :
    S.r = T.r ∧ S.q = T.q ∧ S.stepCount = T.stepCount :=
  by
    have hz : ∃ n, remainder a b (n + 2) = 0 := by
      by_cases hb : b = 0
      · exact ⟨0, remainder_succ_of_zero (by simp [remainder, hb])⟩
      exact remainder_two_zero_nonempty (Nat.pos_of_ne_zero hb) hab
    rw [S.r_def, T.r_def, S.q_def, T.q_def, S.stepCount_def hz, T.stepCount_def hz]
    exact ⟨rfl, rfl, rfl⟩

/-- The source's strict decrease `0 < r (i + 1) < r i` for the divisions actually performed:
`r n < r (n - 1)` whenever `1 ≤ n < stepCount`. -/
theorem remainder_lt_of_lt {a b : ℕ} {hab : b ≤ a} (S : EuclidSequenceData a b hab) {n : ℕ}
    (h1 : 1 ≤ n) (h2 : n < S.stepCount) : S.r n < S.r (n - 1) :=
  S.remainder_lt n h1 h2

/-- The source's finite displayed data: the terminal zero `r (stepCount + 1) = 0` and, in the
positive case, the last positive remainder `r stepCount`; for `i < stepCount` the division step
and the strict decrease are the owner's fields. -/
theorem exists_stop_eq {a b : ℕ} {hab : b ≤ a} (hb : 0 < b) (S : EuclidSequenceData a b hab) :
    S.r (S.stepCount + 1) = 0 ∧ 0 < S.r S.stepCount :=
  by
    exact ⟨S.stop, S.remainder_pos (by omega) _ (by omega)⟩

/-- The source's note on `λ` as one statement: `stepCount = 0` exactly when `b = 0`, and
`stepCount` is positive when `b` is. -/
theorem stepCount_eq_zero_iff_and_stepCount_pos {a b : ℕ} {hab : b ≤ a}
    (S : EuclidSequenceData a b hab) :
    (S.stepCount = 0 ↔ b = 0) ∧ (0 < b → 0 < S.stepCount) :=
  by
    have hz : ∃ n, remainder a b (n + 2) = 0 := by
      by_cases hb : b = 0
      · exact ⟨0, remainder_succ_of_zero (by simp [remainder, hb])⟩
      exact remainder_two_zero_nonempty (Nat.pos_of_ne_zero hb) hab
    rw [S.stepCount_def hz]
    exact ⟨EuclidSequence.stepCount_eq_zero_iff hz, fun h => EuclidSequence.stepCount_pos h hz⟩

/-- For positive `b` the owner's `stepCount` is at least `1`. -/
theorem one_le_stepCount {a b : ℕ} {hab : b ≤ a} (hb : 0 < b)
    (S : EuclidSequenceData a b hab) : 1 ≤ S.stepCount :=
  by
    by_contra hw
    have hzero : S.stepCount = 0 := by omega
    have h := S.stop
    rw [hzero, zero_add, S.r_one] at h
    omega

/-- Theorem 4.1.1 (1), in owner form: for positive `b` the last positive remainder is the gcd,
`r stepCount = gcd(a, b)`. -/
theorem gcd_eq_last {a b : ℕ} {hab : b ≤ a} (hb : 0 < b)
    (S : EuclidSequenceData a b hab) :
    S.r S.stepCount = Nat.gcd a b :=
  by
    have h : ∀ n ≤ S.stepCount, Nat.gcd (S.r n) (S.r (n + 1)) = Nat.gcd a b := by
      intro n
      induction n with
      | zero =>
        intro hn
        rw [S.r_zero, S.r_one]
      | succ n ih =>
        intro hn
        have hn' : n < S.stepCount := by omega
        have he := ih (by omega)
        rw [S.division n hn', Nat.gcd_mul_left_add_left, Nat.gcd_comm (S.r (n + 2))] at he
        exact he
    simpa [S.stop] using h S.stepCount (by omega)

/-- Theorem 4.1.1 (1), owner form at positive `a ≥ b`, including `b = 0`: `r stepCount` is the
gcd of the inputs. At `b = 0` the column is frozen with `r 1 = 0`, so this concerns
`stepCount = 0` and the value `r 0 = a = gcd(a, 0)` rather than the last positive remainder. -/
theorem gcd_eq_last_of_pos {a b : ℕ} {hab : b ≤ a} (ha : 0 < a)
    (S : EuclidSequenceData a b hab) :
    S.r S.stepCount = Nat.gcd a b :=
  by
    have h : ∀ n ≤ S.stepCount, Nat.gcd (S.r n) (S.r (n + 1)) = Nat.gcd a b := by
      intro n
      induction n with
      | zero =>
        intro hn
        rw [S.r_zero, S.r_one]
      | succ n ih =>
        intro hn
        have hn' : n < S.stepCount := by omega
        have he := ih (by omega)
        rw [S.division n hn', Nat.gcd_mul_left_add_left, Nat.gcd_comm (S.r (n + 2))] at he
        exact he
    simpa [S.stop] using h S.stepCount (by omega)

/-- A run with lambda divisions requires an initial divisor at least fib(lambda+1). -/
theorem fib_le_initial_divisor {a b : ℕ} {hab : b ≤ a} (hb : 0 < b)
    (S : EuclidSequenceData a b hab) :
    Nat.fib (S.stepCount + 1) ≤ b := by
      have ha : 0 < a := lt_of_lt_of_le hb hab
      have hstrict (n : ℕ) (hn : 0 < n) (hcount : n < S.stepCount) :
          S.r (n + 1) < S.r n := by
        cases n with
        | zero => omega
        | succ n =>
          have hne : remainder a b (n + 1) ≠ 0 := by
            rw [← S.r_def]
            exact S.minimal n (by omega)
          rw [S.r_def]
          change remainder a b (n + 2) < remainder a b (n + 1)
          rw [remainder_succ_of_nonzero hne]
          exact Nat.mod_lt _ (Nat.pos_of_ne_zero hne)
      have hstep (n : ℕ) (hn : 0 < n) (hcount : n < S.stepCount) :
          S.r (n + 1) + S.r (n + 2) ≤ S.r n := by
        have hq : 0 < S.q n := by
          have hle := (hstrict n hn hcount).le
          have hp := Nat.pos_of_ne_zero (S.minimal n hcount)
          rw [S.q_def]
          unfold quotient
          rw [← S.r_def]
          exact Nat.div_pos hle hp
        calc
          _ ≤ S.r (n + 1) * S.q n + S.r (n + 2) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hq) _
          _ = _ := (S.division n hcount).symm
      have hfirst (hcount : 1 < S.stepCount) : 2 ≤ S.r (S.stepCount - 1) := by
        have hlt := hstrict (S.stepCount - 1) (by omega) (by omega)
        rw [show S.stepCount - 1 + 1 = S.stepCount by omega] at hlt
        have hp := S.remainder_pos ha S.stepCount (by omega)
        omega
      have hfib : ∀ j < S.stepCount, Nat.fib (j + 2) ≤ S.r (S.stepCount - j) := by
        intro j
        induction j using Nat.twoStepInduction with
        | zero =>
          intro _
          rw [Nat.sub_zero, show Nat.fib (0 + 2) = 1 by decide]
          exact S.remainder_pos ha _ (by omega)
        | one =>
          intro hj
          rw [show Nat.fib (1 + 2) = 2 by decide]
          exact hfirst hj
        | more j ih ih' =>
          intro hj
          have h1 : S.stepCount - (j + 2) + 1 = S.stepCount - (j + 1) := by omega
          have h2 : S.stepCount - (j + 2) + 2 = S.stepCount - j := by omega
          have hstep' := hstep (S.stepCount - (j + 2)) (by omega) (by omega)
          rw [h1, h2] at hstep'
          rw [Nat.fib_add_two, Nat.add_comm (Nat.fib (j + 2))]
          exact (Nat.add_le_add (ih' (by omega)) (ih (by omega))).trans hstep'
      have hcount := S.one_le_stepCount hb
      have h := hfib (S.stepCount - 1) (by omega)
      rwa [show S.stepCount - 1 + 2 = S.stepCount + 1 by omega,
        show S.stepCount - (S.stepCount - 1) = 1 by omega, S.r_one] at h

/-- The last positive remainder does not exceed the input b. -/
theorem last_le_b {a b : ℕ} {hab : b ≤ a} (hb : 0 < b) (S : EuclidSequenceData a b hab) :
    S.r S.stepCount ≤ b :=
  by
    have hstrict (n : ℕ) (hn : 0 < n) (hcount : n < S.stepCount) :
        S.r (n + 1) < S.r n := by
      cases n with
      | zero => omega
      | succ n =>
        have hne : remainder a b (n + 1) ≠ 0 := by
          rw [← S.r_def]
          exact S.minimal n (by omega)
        rw [S.r_def]
        change remainder a b (n + 2) < remainder a b (n + 1)
        rw [remainder_succ_of_nonzero hne]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero hne)
    have hall : ∀ n, 0 < n → n ≤ S.stepCount → S.r n ≤ b := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro hn hcount
        by_cases hn0 : n = 0
        · subst n
          change S.r 1 ≤ b
          rw [S.r_one]
        · exact (hstrict n (by omega) (by omega)).le.trans (ih (by omega) (by omega))
    exact hall _ (S.one_le_stepCount hb) le_rfl

/-- The source's backwards growth estimate compares an earlier remainder with phi^i. -/
theorem goldenRatio_pow_le_earlier_remainder {a b i : ℕ} {hab : b ≤ a}
    (S : EuclidSequenceData a b hab) (hi : i < S.stepCount) :
    Real.goldenRatio ^ i ≤ (S.r (S.stepCount - i) : ℝ) := by
      have ha : 0 < a := by
        have hb0 := S.minimal 0 (by omega)
        rw [S.r_one] at hb0
        omega
      have hstrict (n : ℕ) (hn : 0 < n) (hcount : n < S.stepCount) :
          S.r (n + 1) < S.r n := by
        cases n with
        | zero => omega
        | succ n =>
          have hne : remainder a b (n + 1) ≠ 0 := by
            rw [← S.r_def]
            exact S.minimal n (by omega)
          rw [S.r_def]
          change remainder a b (n + 2) < remainder a b (n + 1)
          rw [remainder_succ_of_nonzero hne]
          exact Nat.mod_lt _ (Nat.pos_of_ne_zero hne)
      have hstep (n : ℕ) (hn : 0 < n) (hcount : n < S.stepCount) :
          S.r (n + 1) + S.r (n + 2) ≤ S.r n := by
        have hq : 0 < S.q n := by
          have hle := (hstrict n hn hcount).le
          have hp := Nat.pos_of_ne_zero (S.minimal n hcount)
          rw [S.q_def]
          unfold quotient
          rw [← S.r_def]
          exact Nat.div_pos hle hp
        calc
          _ ≤ S.r (n + 1) * S.q n + S.r (n + 2) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hq) _
          _ = _ := (S.division n hcount).symm
      have hfirst (hcount : 1 < S.stepCount) : 2 ≤ S.r (S.stepCount - 1) := by
        have hlt := hstrict (S.stepCount - 1) (by omega) (by omega)
        rw [show S.stepCount - 1 + 1 = S.stepCount by omega] at hlt
        have hp := S.remainder_pos ha S.stepCount (by omega)
        omega
      revert hi
      induction i using Nat.twoStepInduction with
      | zero =>
        intro _
        rw [Nat.sub_zero, pow_zero]
        exact_mod_cast S.remainder_pos ha S.stepCount (by omega)
      | one =>
        intro hcount
        rw [pow_one]
        exact Real.goldenRatio_lt_two.le.trans (by exact_mod_cast hfirst hcount)
      | more j ih ih' =>
        intro hj
        have h1 : S.stepCount - (j + 2) + 1 = S.stepCount - (j + 1) := by omega
        have h2 : S.stepCount - (j + 2) + 2 = S.stepCount - j := by omega
        have hstep' := hstep (S.stepCount - (j + 2)) (by omega) (by omega)
        rw [h1, h2] at hstep'
        have hs : (S.r (S.stepCount - (j + 1)) : ℝ) + S.r (S.stepCount - j) ≤
            S.r (S.stepCount - (j + 2)) := by exact_mod_cast hstep'
        linarith [ih (by omega), ih' (by omega), Real.goldenRatio_pow_sub_goldenRatio_pow j]

/-- Theorem 4.1.1 (2), source-literal logarithmic form: for `b > 1` the number `stepCount` of
divisions satisfies `stepCount < logb φ b + 1 = log b / log φ + 1`, where
`φ = (1 + √5) / 2` is `Real.goldenRatio`. -/
theorem stepCount_bound {a b : ℕ} {hab : b ≤ a} (hb : 1 < b)
    (S : EuclidSequenceData a b hab) :
    (S.stepCount : ℝ) < Real.log (b : ℝ) / Real.log Real.goldenRatio + 1 :=
  by
    have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hφlog := Real.log_pos Real.one_lt_goldenRatio
    have hcount := S.one_le_stepCount (show 0 < b by omega)
    by_cases he : S.stepCount = 1
    · rw [he, Nat.cast_one]
      have hb'' : (1 : ℝ) < b := by exact_mod_cast hb
      have h := div_pos (Real.log_pos hb'') hφlog
      linarith
    · have hfib : ∀ j, Real.goldenRatio ^ (j + 1) < (Nat.fib (j + 3) : ℝ) := by
        intro j
        induction j using Nat.twoStepInduction with
        | zero =>
          rw [show Nat.fib (0 + 3) = 2 by decide, pow_one, Nat.cast_ofNat]
          exact Real.goldenRatio_lt_two
        | one =>
          rw [show Nat.fib (1 + 3) = 3 by decide, Nat.cast_ofNat, Real.goldenRatio_sq]
          linarith [Real.goldenRatio_lt_two]
        | more j ih ih' =>
          rw [show j + 2 + 3 = (j + 3) + 2 by rfl, Nat.fib_add_two, Nat.cast_add]
          change Real.goldenRatio ^ (j + 3) < (Nat.fib (j + 3) : ℝ) + Nat.fib (j + 4)
          linarith [Real.goldenRatio_pow_sub_goldenRatio_pow (j + 1)]
      have hf := hfib (S.stepCount - 2)
      have hbFib : (Nat.fib (S.stepCount + 1) : ℝ) ≤ b := by
        exact_mod_cast S.fib_le_initial_divisor (show 0 < b by omega)
      rw [show S.stepCount - 2 + 3 = S.stepCount + 1 by omega,
        show S.stepCount - 2 + 1 = S.stepCount - 1 by omega] at hf
      have hlog : ((S.stepCount - 1 : ℕ) : ℝ) < Real.logb Real.goldenRatio (b : ℝ) :=
        (Real.lt_logb_iff_rpow_lt Real.one_lt_goldenRatio hb').mpr (by
          rw [Real.rpow_natCast]
          exact hf.trans_le hbFib)
      rw [Nat.cast_sub hcount, Nat.cast_one] at hlog
      unfold Real.logb at hlog
      linarith

end EuclidSequenceData

/-- The Euclidean remainder sequence on consecutive positive Fibonacci numbers. -/
def ofFibonacci (n : ℕ) (hb : 0 < n) :
    EuclidSequenceData (Nat.fib (n + 1)) (Nat.fib n)
      (Nat.fib_le_fib_succ (n := n)) :=
  EuclidSequence.ofNat _ _ _
    (remainder_two_zero_nonempty (Nat.fib_pos.mpr hb) (Nat.fib_le_fib_succ (n := n)))

/-- The (zero-based) executed quotients of the Fibonacci example. -/
theorem ofFibonacci_q {n j : ℕ} (hb : 0 < n) (hj : j < max 1 (n - 1)) :
    (ofFibonacci n hb).q j = Nat.fib (n + 1 - j) / Nat.fib (n - j) :=
  sorry

/-- The run stops after dividing 2 by 1, except for the initial pair (1,1). -/
theorem ofFibonacci_stepCount {n : ℕ} (hb : 0 < n) :
    (ofFibonacci n hb).stepCount = max 1 (n - 1) :=
  sorry

/-- Consecutive positive Fibonacci numbers are coprime. -/
theorem ofFibonacci_last {n : ℕ} (hb : 0 < n) :
    (ofFibonacci n hb).r (ofFibonacci n hb).stepCount = 1 :=
  sorry

end EuclidSequence
