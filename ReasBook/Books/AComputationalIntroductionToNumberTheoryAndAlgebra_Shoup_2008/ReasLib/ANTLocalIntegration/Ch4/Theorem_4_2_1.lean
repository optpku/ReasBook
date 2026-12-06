/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_2_1_Extended

/-!
# Theorem 4.2.1: the extended Euclidean coefficient columns

Source (Shoup, §4.2, printed as Theorem 4.3). Let `a ≥ b ≥ 0` and let `r 0, …, r (λ+1)` and
`q 1, …, q λ` be the remainder and quotient columns of Theorem 4.1.1. Define integers
`s 0 = 1`, `t 0 = 0`, `s 1 = 0`, `t 1 = 1`, `s (i+2) = s i - s (i+1) * q (i+1)`,
`t (i+2) = t i - t (i+1) * q (i+1)`. Then for the coefficient columns of `C : Coeffs S`,
`a s i + b t i = r i` on `i = 0, …, λ+1` (so in particular `a s λ + b t λ = gcd a b`),
consecutive `2 × 2` determinants alternate, every coefficient pair is coprime, the signs and
absolute values behave as in the recurrence, and the four size bounds of parts (v) and (vi) hold.

The source PDF prints the `1`-indexed recurrence `s (i+1) = s (i-1) - s i * q i` (and likewise
for `t`), which is the same as the implemented `q (i+1)` shift. The concrete columns live in
`Ch4/Theorem_4_2_1_Extended` (`coeffColumns`, `Coeffs`), whose `Coeffs` carries only the
construction data and base/recurrence equations. Here the
source clauses are stated as independent atomic theorems; absolute values are `Int.natAbs` and the
half-bounds are the equivalent doubled inequalities over `ℕ`.
-/

@[expose] public section

namespace EuclidSequence

variable {a b : ℕ} {hab : b ≤ a} {S : EuclidSequenceData a b hab}

/-- Theorem 4.2.1 (1): for the coefficient columns of `C`, the Bézout identity `a s i + b t i = r i`
holds for every `i = 0, …, λ + 1`. -/
theorem Coeffs.bezout_eq {S : EuclidSequenceData a b hab} (C : Coeffs S) :
    ∀ i ≤ S.stepCount + 1, (a : ℤ) * C.s i + (b : ℤ) * C.t i = (S.r i : ℤ) :=
  by
    intro i
    induction i using Nat.twoStepInduction with
    | zero =>
        intro hi
        simp [C.s_zero, C.t_zero, S.r_zero]
    | one =>
        intro hi
        simp [C.s_one, C.t_one, S.r_one]
    | more n h0 h1 =>
        intro hi
        have hn : n < S.stepCount := by omega
        have hdiv : (S.r n : ℤ) = (S.r (n + 1) : ℤ) * C.q (n + 1) +
            (S.r (n + 2) : ℤ) := by
          rw [C.q_eq]
          exact_mod_cast S.division n hn
        rw [C.s_recur n, C.t_recur n]
        calc
          _ = ((a : ℤ) * C.s n + (b : ℤ) * C.t n) -
              ((a : ℤ) * C.s (n + 1) + (b : ℤ) * C.t (n + 1)) * C.q (n + 1) := by ring
          _ = _ := by
            rw [h0 (by omega), h1 (by omega)]
            linarith

/-- Theorem 4.2.1 (2), in particular: `a s λ + b t λ = gcd(a, b)` at the last positive remainder
index `λ = stepCount`. -/
theorem Coeffs.bezout_gcd {S : EuclidSequenceData a b hab} (C : Coeffs S) (ha : 0 < a) :
    (a : ℤ) * C.s S.stepCount + (b : ℤ) * C.t S.stepCount = (Nat.gcd a b : ℤ) :=
  by
    rw [C.bezout_eq S.stepCount (by omega), S.gcd_eq_last_of_pos ha]

/-- Theorem 4.2.1 (3): for `i = 0, …, λ` the consecutive `2 × 2` coefficient determinant is
`s i t (i+1) - t i s (i+1) = (-1)^i`. -/
theorem Coeffs.det_alt {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : i ≤ S.stepCount) :
    C.s i * C.t (i + 1) - C.t i * C.s (i + 1) = (-1 : ℤ) ^ i :=
  by
    revert hi
    induction i with
    | zero =>
        intro hi
        simp [C.s_zero, C.t_zero, C.s_one, C.t_one]
    | succ i ih =>
        intro hi
        have h := ih (by omega)
        change C.s (i + 1) * C.t (i + 2) - C.t (i + 1) * C.s (i + 2) =
          (-1 : ℤ) ^ (i + 1)
        rw [C.t_recur i, C.s_recur i]
        calc
          _ = -(C.s i * C.t (i + 1) - C.t i * C.s (i + 1)) := by ring
          _ = -((-1 : ℤ) ^ i) := by rw [h]
          _ = (-1 : ℤ) ^ (i + 1) := by rw [pow_succ] <;> ring

/-- Theorem 4.2.1 (4): for `i = 0, …, λ + 1` the coefficient pair `(s i, t i)` is coprime,
`gcd(|s i|, |t i|) = 1`. -/
theorem Coeffs.coprime {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : i ≤ S.stepCount + 1) :
    Nat.gcd (C.s i).natAbs (C.t i).natAbs = 1 :=
  by
    cases i with
    | zero => simp [C.s_zero, C.t_zero]
    | succ j =>
        have hd :
            (Int.gcd (C.s (j + 1)) (C.t (j + 1)) : ℤ) ∣ (-1 : ℤ) ^ j := by
          rw [← C.det_alt j (by omega)]
          apply dvd_sub
          · exact dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _
          · first
            | exact dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _
            | exact dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _
        apply Nat.dvd_one.mp
        simpa [Int.natAbs_pow, Int.gcd_def] using (Int.natCast_dvd.mp hd)

/-- Theorem 4.2.1 (5): for `i = 0, …, λ` consecutive `t`-coefficients have opposite weak sign,
`t i * t (i+1) ≤ 0`. -/
theorem Coeffs.t_mul_nonpos {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : i ≤ S.stepCount) :
    C.t i * C.t (i + 1) ≤ 0 :=
  by
    revert hi
    induction i with
    | zero =>
      intro hi
      simp [C.t_zero]
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have hq : 0 ≤ C.q (i + 1) := by
        rw [C.q_eq]
        positivity
      change C.t (i + 1) * C.t (i + 2) ≤ 0
      rw [C.t_recur]
      nlinarith [mul_nonneg (sq_nonneg (C.t (i + 1))) hq]

/-- Theorem 4.2.1 (6): for `i = 0, …, λ` the `t`-coefficients are nondecreasing in absolute
value, `|t i| ≤ |t (i+1)|`. -/
theorem Coeffs.t_abs_le {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : i ≤ S.stepCount) :
    (C.t i).natAbs ≤ (C.t (i + 1)).natAbs :=
  by
    have quotient_positive {n : ℕ} (hn : n < S.stepCount) : 0 < C.q (n + 1) := by
      rw [C.q_eq]
      have hpos : 0 < S.r (n + 1) := Nat.pos_of_ne_zero (S.minimal n hn)
      have hle : S.r (n + 1) ≤ S.r n := by
        cases n with
        | zero => simpa [S.r_zero, S.r_one] using hab
        | succ n =>
          rw [S.r_def]
          have hne : remainder a b (n + 1) ≠ 0 := by
            rw [← S.r_def]
            exact S.minimal n (by omega)
          change remainder a b (n + 2) ≤ remainder a b (n + 1)
          rw [remainder_succ_of_nonzero hne]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)).le
      rw [S.q_def]
      unfold quotient
      rw [← S.r_def]
      exact_mod_cast Nat.div_pos hle hpos
    have abs_growth (x y q : ℤ) (hxy : x * y ≤ 0) (hq : 0 < q) : y.natAbs ≤ (x - y * q).natAbs := by
      have hq' : 0 ≤ q - 1 := by omega
      rw [mul_comm] at hxy
      have hcast : |y| ≤ |x - y * q| := by
        rcases lt_trichotomy 0 y with hy | hy | hy
        · have hx : x ≤ 0 := nonpos_of_mul_nonpos_right hxy hy
          have hs : x - y*q ≤ -y := by nlinarith [mul_nonneg hy.le hq']
          rw [abs_of_nonneg hy.le, abs_of_nonpos (by omega)]
          omega
        · subst y
          simp
        · have hx : 0 ≤ x := nonneg_of_mul_nonpos_right hxy hy
          have hs : -y ≤ x-y*q := by nlinarith [mul_nonneg (neg_nonneg.mpr hy.le) hq']
          rw [abs_of_nonpos hy.le, abs_of_nonneg (by omega)]
          exact hs
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hcast
      exact_mod_cast hcast
    cases i with
    | zero => simp [C.t_zero]
    | succ i =>
      change (C.t (i+1)).natAbs ≤ (C.t (i+2)).natAbs
      rw [C.t_recur]
      exact abs_growth _ _ _ (C.t_mul_nonpos i (by omega)) (quotient_positive (by omega))

/-- Theorem 4.2.1 (7): for `i = 1, …, λ` consecutive `s`-coefficients have opposite weak sign,
`s i * s (i+1) ≤ 0`. -/
theorem Coeffs.s_mul_nonpos {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ S.stepCount) :
    C.s i * C.s (i + 1) ≤ 0 :=
  by
    clear hi
    revert hi'
    induction i with
    | zero =>
      intro hi
      simp [C.s_one]
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have hq : 0 ≤ C.q (i + 1) := by
        rw [C.q_eq]
        positivity
      change C.s (i + 1) * C.s (i + 2) ≤ 0
      rw [C.s_recur]
      nlinarith [mul_nonneg (sq_nonneg (C.s (i + 1))) hq]

/-- Theorem 4.2.1 (8): for `i = 1, …, λ` the `s`-coefficients are nondecreasing in absolute
value, `|s i| ≤ |s (i+1)|`. -/
theorem Coeffs.s_abs_le {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ S.stepCount) :
    (C.s i).natAbs ≤ (C.s (i + 1)).natAbs :=
  by
    have quotient_positive {n : ℕ} (hn : n < S.stepCount) : 0 < C.q (n + 1) := by
      rw [C.q_eq]
      have hpos : 0 < S.r (n + 1) := Nat.pos_of_ne_zero (S.minimal n hn)
      have hle : S.r (n + 1) ≤ S.r n := by
        cases n with
        | zero => simpa [S.r_zero, S.r_one] using hab
        | succ n =>
          rw [S.r_def]
          have hne : remainder a b (n + 1) ≠ 0 := by
            rw [← S.r_def]
            exact S.minimal n (by omega)
          change remainder a b (n + 2) ≤ remainder a b (n + 1)
          rw [remainder_succ_of_nonzero hne]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)).le
      rw [S.q_def]
      unfold quotient
      rw [← S.r_def]
      exact_mod_cast Nat.div_pos hle hpos
    have abs_growth (x y q : ℤ) (hxy : x * y ≤ 0) (hq : 0 < q) : y.natAbs ≤ (x - y * q).natAbs := by
      have hq' : 0 ≤ q - 1 := by omega
      rw [mul_comm] at hxy
      have hcast : |y| ≤ |x - y * q| := by
        rcases lt_trichotomy 0 y with hy | hy | hy
        · have hx : x ≤ 0 := nonpos_of_mul_nonpos_right hxy hy
          have hs : x - y*q ≤ -y := by nlinarith [mul_nonneg hy.le hq']
          rw [abs_of_nonneg hy.le, abs_of_nonpos (by omega)]
          omega
        · subst y
          simp
        · have hx : 0 ≤ x := nonneg_of_mul_nonpos_right hxy hy
          have hs : -y ≤ x-y*q := by nlinarith [mul_nonneg (neg_nonneg.mpr hy.le) hq']
          rw [abs_of_nonpos hy.le, abs_of_nonneg (by omega)]
          exact hs
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hcast
      exact_mod_cast hcast
    cases i with
    | zero => omega
    | succ i =>
      by_cases hzero : i = 0
      · subst i
        simp [C.s_one]
      change (C.s (i+1)).natAbs ≤ (C.s (i+2)).natAbs
      rw [C.s_recur]
      exact abs_growth _ _ _ (C.s_mul_nonpos i (by omega) (by omega)) (quotient_positive (by omega))

/-- Theorem 4.2.1 (9): for `i = 1, …, λ + 1` the bound `r (i-1) * |t i| ≤ a` holds. -/
theorem Coeffs.t_mul_bound {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ S.stepCount + 1) :
    S.r (i - 1) * (C.t i).natAbs ≤ a :=
  by
    have weight_le (x y r u : ℤ) (hxy : x * y ≤ 0) (hr : 0 ≤ r) (hu : 0 ≤ u) : r * |y| ≤ |r * y - u * x| := by
      rcases lt_trichotomy 0 x with hx | hx | hx
      · have hy : y ≤ 0 := nonpos_of_mul_nonpos_right hxy hx
        have h1 : r*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hy
        have h2 : 0 ≤ u*x := mul_nonneg hu hx.le
        rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)]
        nlinarith
      · subst x
        simp [abs_mul, abs_of_nonneg hr]
      · have hy : 0 ≤ y := nonneg_of_mul_nonpos_right hxy hx
        have h1 : 0 ≤ r*y := mul_nonneg hr hy
        have h2 : u*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hx.le
        rw [abs_of_nonneg hy, abs_of_nonneg (by linarith)]
        nlinarith
    cases i with
    | zero => omega
    | succ j =>
      have hj : j ≤ S.stepCount := by omega
      have he0 := C.bezout_eq j (by omega)
      have he1 := C.bezout_eq (j + 1) (by omega)
      have hid : (S.r j : ℤ)*C.t (j+1) - (S.r (j+1) : ℤ)*C.t j =
          (a : ℤ)*(-1)^j := by
        calc
          _ = (a : ℤ)*(C.s j*C.t (j+1)-C.t j*C.s (j+1)) := by rw [← he0, ← he1] <;> ring
          _ = _ := by rw [C.det_alt j hj]
      have h := weight_le (C.t j) (C.t (j+1)) (S.r j : ℤ) (S.r (j+1) : ℤ)
        (C.t_mul_nonpos j hj) (by positivity) (by positivity)
      rw [hid, abs_mul, abs_pow, Int.abs_eq_natAbs] at h
      norm_num [abs_of_nonneg (Int.natCast_nonneg a)] at h
      rw [Int.abs_eq_natAbs] at h
      change S.r j * (C.t (j+1)).natAbs ≤ a
      exact_mod_cast h

/-- Theorem 4.2.1 (10): for `i = 1, …, λ + 1` the bound `r (i-1) * |s i| ≤ b` holds. -/
theorem Coeffs.s_mul_bound {S : EuclidSequenceData a b hab} (C : Coeffs S) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ S.stepCount + 1) :
    S.r (i - 1) * (C.s i).natAbs ≤ b :=
  by
    have weight_le (x y r u : ℤ) (hxy : x * y ≤ 0) (hr : 0 ≤ r) (hu : 0 ≤ u) : r * |y| ≤ |r * y - u * x| := by
      rcases lt_trichotomy 0 x with hx | hx | hx
      · have hy : y ≤ 0 := nonpos_of_mul_nonpos_right hxy hx
        have h1 : r*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hy
        have h2 : 0 ≤ u*x := mul_nonneg hu hx.le
        rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)]
        nlinarith
      · subst x
        simp [abs_mul, abs_of_nonneg hr]
      · have hy : 0 ≤ y := nonneg_of_mul_nonpos_right hxy hx
        have h1 : 0 ≤ r*y := mul_nonneg hr hy
        have h2 : u*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hx.le
        rw [abs_of_nonneg hy, abs_of_nonneg (by linarith)]
        nlinarith
    cases i with
    | zero => omega
    | succ j =>
      have hj : j ≤ S.stepCount := by omega
      have he0 := C.bezout_eq j (by omega)
      have he1 := C.bezout_eq (j + 1) (by omega)
      have hid : (S.r j : ℤ)*C.s (j+1) - (S.r (j+1) : ℤ)*C.s j =
          -(b : ℤ)*(-1)^j := by
        calc
          _ = -(b : ℤ)*(C.s j*C.t (j+1)-C.t j*C.s (j+1)) := by rw [← he0, ← he1] <;> ring
          _ = _ := by rw [C.det_alt j hj]
      have hsign : C.s j * C.s (j+1) ≤ 0 := by
        by_cases hzero : j = 0
        · subst j
          simp [C.s_one]
        exact C.s_mul_nonpos j (by omega) hj
      have h := weight_le (C.s j) (C.s (j+1)) (S.r j : ℤ) (S.r (j+1) : ℤ)
        hsign (by positivity) (by positivity)
      rw [hid, abs_mul, abs_pow, Int.abs_eq_natAbs] at h
      norm_num [abs_neg, abs_of_nonneg (Int.natCast_nonneg b)] at h
      rw [Int.abs_eq_natAbs] at h
      change S.r j * (C.s (j+1)).natAbs ≤ b
      exact_mod_cast h

/-- Theorem 4.2.1 (11): if `a > 0` then for `i = 1, …, λ + 1` the bound `|t i| ≤ a` holds. -/
theorem Coeffs.t_abs_bound {S : EuclidSequenceData a b hab} (C : Coeffs S) (ha : 0 < a) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ S.stepCount + 1) :
    (C.t i).natAbs ≤ a :=
  by
    have hp := S.remainder_pos ha (i - 1) (by omega)
    exact (Nat.le_mul_of_pos_left _ hp).trans (C.t_mul_bound i hi hi')

/-- Theorem 4.2.1 (12): if `a > 0` then for `i = 1, …, λ + 1` the bound `|s i| ≤ b` holds. -/
theorem Coeffs.s_abs_bound {S : EuclidSequenceData a b hab} (C : Coeffs S) (ha : 0 < a) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ S.stepCount + 1) :
    (C.s i).natAbs ≤ b :=
  by
    have hp := S.remainder_pos ha (i - 1) (by omega)
    exact (Nat.le_mul_of_pos_left _ hp).trans (C.s_mul_bound i hi hi')

/-- Theorem 4.2.1 (13): if `a > 1` and `b > 0` then the final bound `|t λ| ≤ a / 2` holds, in
the equivalent doubled form `2 * |t λ| ≤ a`. -/
theorem Coeffs.t_half {S : EuclidSequenceData a b hab} (C : Coeffs S) (ha : 1 < a) (hb : 0 < b) :
    2 * (C.t S.stepCount).natAbs ≤ a :=
  by
    have count_pos : 0 < S.stepCount := by
      by_contra h
      have hzero : S.stepCount = 0 := by omega
      have hs := S.stop
      rw [hzero, zero_add, S.r_one] at hs
      omega
    have penultimate_gt_one (ha : 0 < a) (hl : 2 ≤ S.stepCount) : 2 ≤ S.r (S.stepCount - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, S.stepCount = k + 2 := ⟨S.stepCount - 2, by omega⟩
      have hpos : 0 < S.r (k + 2) := S.remainder_pos ha (k + 2) (by omega)
      have hlt : S.r (k + 2) < S.r (k + 1) := by
        have hn : remainder a b (k + 1) ≠ 0 := by
          rw [← S.r_def]
          exact S.minimal k (by omega)
        rw [S.r_def, remainder_succ_of_nonzero hn]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
      rw [hk]
      have hs : k + 2 - 1 = k + 1 := by omega
      rw [hs]
      omega
    have hp : 0 < S.stepCount := count_pos
    by_cases h : S.stepCount = 1
    · simpa [h, C.t_one] using (show 2 ≤ a by omega)
    · exact (Nat.mul_le_mul_right _ (penultimate_gt_one (by omega) (by omega))).trans
        (C.t_mul_bound S.stepCount (by omega) (by omega))

/-- Theorem 4.2.1 (14): if `a > 1` and `b > 0` then the final bound `|s λ| ≤ b / 2` holds, in
the equivalent doubled form `2 * |s λ| ≤ b`. -/
theorem Coeffs.s_half {S : EuclidSequenceData a b hab} (C : Coeffs S) (ha : 1 < a) (hb : 0 < b) :
    2 * (C.s S.stepCount).natAbs ≤ b :=
  by
    have count_pos : 0 < S.stepCount := by
      by_contra h
      have hzero : S.stepCount = 0 := by omega
      have hs := S.stop
      rw [hzero, zero_add, S.r_one] at hs
      omega
    have penultimate_gt_one (ha : 0 < a) (hl : 2 ≤ S.stepCount) : 2 ≤ S.r (S.stepCount - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, S.stepCount = k + 2 := ⟨S.stepCount - 2, by omega⟩
      have hpos : 0 < S.r (k + 2) := S.remainder_pos ha (k + 2) (by omega)
      have hlt : S.r (k + 2) < S.r (k + 1) := by
        have hn : remainder a b (k + 1) ≠ 0 := by
          rw [← S.r_def]
          exact S.minimal k (by omega)
        rw [S.r_def, remainder_succ_of_nonzero hn]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
      rw [hk]
      have hs : k + 2 - 1 = k + 1 := by omega
      rw [hs]
      omega
    have hp : 0 < S.stepCount := count_pos
    by_cases h : S.stepCount = 1
    · simp [h, C.s_one]
    · exact (Nat.mul_le_mul_right _ (penultimate_gt_one (by omega) (by omega))).trans
        (C.s_mul_bound S.stepCount (by omega) (by omega))


/-- The Bézout output also covers a=b=0. -/
theorem Coeffs.bezout_gcd_all {S : EuclidSequenceData a b hab} (C : Coeffs S) :
    (a : ℤ) * C.s S.stepCount + (b : ℤ) * C.t S.stepCount = (Nat.gcd a b : ℤ) := by
      by_cases ha : 0 < a
      · exact C.bezout_gcd ha
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        simp [ha0, hb0]

end EuclidSequence
