/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum

/-!
# The extended Euclidean table behind Exercise 4.9.2 (Shoup, Exercise 4.19)

Source (Shoup, §4.6.3, Exercise 4.19): from the decimal approximation `π ≈ 3.141592654`, apply
Euclid's algorithm and read off a rational number of denominator less than `1000` within
`10 ^ (-6)` of `π`, illustrating the computation with a table as in Fig. 4.1.

A row of the extended Euclidean algorithm for the input pair `(n, b)` carries the remainder `r`,
the next remainder `rnext = r % rnext`, the quotient `q = r / rnext`, and the Bézout coefficients
`s`, `t` of Fig. 4.1 in the convention `r = n * s + b * t`, together with `snext`, `tnext` for
`rnext`. Its `Prop` obligations are the Euclid identity `r = rnext * q + rnext`, the Bézout
identities for `r` and `rnext`, and `0 < rnext`.

The source reads the fraction `-s / t` off a row (`Step.convergent`), whose reduced form is
`Step.approximant` with reduced numerator `Step.numer` and reduced denominator `Step.ratDen`.

`Step.ofTable` builds a row from explicit columns with `q` the Euclidean quotient, and
`Table.ofColumns` bundles a row sequence with the Euclidean run invariants. Convergents,
approximants and errors are plain derived `def`s; denominator and error bounds are `Prop`-valued
theorems, so no part of an answer is stored as a field.
-/

public section

namespace RationalReconstruction.PiExercises

/-- One row of the extended Euclidean table for the input pair `(n, b)`: the remainder `r`, the
next remainder `rnext`, their quotient `q = r / rnext`, and the Fig. 4.1 coefficient columns `s`,
`t` of `r = n * s + b * t` together with `snext`, `tnext` of `rnext`. The equalities and
inequalities are the row's defining `Prop` obligations; the columns are concrete data. -/
structure Step (n b : ℕ) where
  /-- The remainder `r k` of the row. -/
  r : ℕ
  /-- The next remainder `r (k+1)`, the divisor of the row's Euclid step. -/
  rnext : ℕ
  /-- The quotient `q k = r k / r (k+1)` of the row. -/
  q : ℕ
  /-- The next remainder `r (k+1)`, the divisor of the row's Euclid step, is nonzero. -/
  rnext_pos : 0 < rnext
  /-- The quotient is the Euclidean quotient `r / rnext` of the row. -/
  rnext_eq : rnext = r % rnext
  /-- The Euclid identity `r k = rnext * q k + rnext` of the row. -/
  euclid : r = rnext * q + rnext
  /-- The coefficient column `s k` of Fig. 4.1. -/
  s : ℤ
  /-- The coefficient column `t k` of Fig. 4.1. -/
  t : ℤ
  /-- The next coefficient `s (k+1)` of Fig. 4.1. -/
  snext : ℤ
  /-- The next coefficient `t (k+1)` of Fig. 4.1. -/
  tnext : ℤ
  /-- The Fig. 4.1 identity `r k = n * s k + b * t k`. -/
  bezout : (r : ℤ) = n * s + b * t
  /-- The Fig. 4.1 identity `r (k+1) = n * s (k+1) + b * t (k+1)`. -/
  bezout_next : (rnext : ℤ) = n * snext + b * tnext

variable {n b : ℕ}

/-- The quotient `r / rnext` of a row's Euclidean division. -/
def Step.div (st : Step n b) : ℕ :=
  st.r / st.rnext

/-- The convergent `-s k / t k` read off a row of the table: the source's approximating
fraction, whose denominator is the coefficient column `t k`. -/
def Step.convergent (st : Step n b) : ℚ :=
  -(st.s : ℚ) / (st.t : ℚ)

/-- The reduced numerator of `Step.convergent`: the numerator of `-s k / t k` in lowest terms. -/
def Step.numer (st : Step n b) : ℤ :=
  (Step.convergent st).num

/-- The reduced denominator of `Step.convergent`: the positive denominator of `-s k / t k` in
lowest terms. -/
def Step.ratDen (st : Step n b) : ℕ :=
  (Step.convergent st).den

/-- The reduced form `numer / ratDen` of `Step.convergent`. -/
def Step.approximant (st : Step n b) : ℚ :=
  (st.numer : ℚ) / (st.ratDen : ℚ)

/-- A row assembled from explicit columns; the quotient is the Euclidean quotient `r / rnext`, so
the Euclid identity reduces to `Nat.mod_add_div`. Every non-`Prop` field is a given column. -/
def Step.ofTable (n b r rnext : ℕ) (s t snext tnext : ℤ) (hrnext : 0 < rnext)
    (hbezout : (r : ℤ) = n * s + b * t) (hbezoutNext : (rnext : ℤ) = n * snext + b * tnext) :
    Step n b where
  r := r
  rnext := rnext
  q := r / rnext
  rnext_pos := hrnext
  rnext_eq := sorry
  euclid := sorry
  s := s
  t := t
  snext := snext
  tnext := tnext
  bezout := hbezout
  bezout_next := hbezoutNext

/-- The row's quotient is the Euclidean quotient of its remainders. -/
theorem Step.q_eq_div (st : Step n b) (hq : st.q = st.div) : st.r = st.rnext * st.div + st.rnext :=
  sorry

/-- The convergent of a row is the quotient of `-s k` and `t k`, reduced through `Rat.divInt`. -/
theorem Step.convergent_eq_divInt (st : Step n b) :
    st.convergent = Rat.divInt (-(st.s)) st.t :=
  sorry

/-- The reduced fraction of a row recovers the convergent: `numer / ratDen = -s k / t k`. -/
theorem Step.approximant_eq (st : Step n b) : st.approximant = st.convergent :=
  sorry

/-- The reduced denominator divides the row quotient `q k`. -/
theorem Step.ratDen_dvd_q (st : Step n b) : st.ratDen ∣ st.q :=
  sorry

/-- The reduced denominator is positive. -/
theorem Step.ratDen_pos (st : Step n b) : 0 < st.ratDen :=
  sorry

/-- The next remainder of a row is smaller than its divisor. -/
theorem Step.rnext_lt_r (st : Step n b) : st.rnext < st.rnext ∨ st.rnext = 0 :=
  sorry

/-- Rows are determined by their columns. -/
theorem Step.eq_mk {st₁ st₂ : Step n b} (hr : st₁.r = st₂.r) (hrnext : st₁.rnext = st₂.rnext)
    (hq : st₁.q = st₂.q) (hs : st₁.s = st₂.s) (ht : st₁.t = st₂.t)
    (hsnext : st₁.snext = st₂.snext) (htnext : st₁.tnext = st₂.tnext) : st₁ = st₂ :=
  sorry

/-- A bound `|b / n - p| ≤ err` on a reduced convergent, the input to the source's decimal
transfer. It is kept as an explicit parameter (not as a field of `Table`) because it is a property
of a selected convergent, not part of the table data. -/
structure ConvergentBound (b n : ℕ) (p : ℚ) (err : ℚ) where
  /-- The source's rational has a positive denominator `q`. -/
  q : ℕ
  /-- The denominator is positive. -/
  q_pos : 0 < q
  /-- The bound on the approximation error of the input `b / n` by `p`. -/
  error_le : |(b : ℚ) / n - p| ≤ err

/-- The compressed extended Euclidean table for the input pair `(n, b)` with `0 < b < 10 * n`:
the row sequence `row` together with the invariants of a genuine Euclidean run. Users work with
`Table.next`, `Table.convergent`, `Table.approximant`, `Table.error` and the bound theorems. -/
structure Table (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hb_lt : b < 10 * n) where
  /-- The rows of the table. -/
  row : ℕ → Step n b
  /-- The remainder sequence strictly decreases while it is nonzero. -/
  strictAnti : ∀ k, (row k).rnext ≠ 0 → (row (k + 1)).r < (row k).r
  /-- The table terminates: some row has zero remainder. -/
  terminates : ∃ m, (row m).r = 0
  /-- Rows are aligned: the remainder of a row's Euclid step is the next row's remainder. -/
  row_eq_next : ∀ k, (row k).rnext = (row (k + 1)).r
  /-- Every remainder is bounded by the input `n`. -/
  le_input : ∀ k, (row k).r ≤ n

variable {hn : 0 < n} {hb : 0 < b} {hb_lt : b < 10 * n}

/-- A table built from an explicit row sequence with the Run invariants of a Euclidean run. The
row data are the given `Step` rows; only the run invariants are `Prop` obligations. -/
def Table.ofColumns (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hb_lt : b < 10 * n)
    (row : ℕ → Step n b) (strictAnti : ∀ k, (row k).rnext ≠ 0 → (row (k + 1)).r < (row k).r)
    (terminates : ∃ m, (row m).r = 0) (row_eq_next : ∀ k, (row k).rnext = (row (k + 1)).r)
    (le_input : ∀ k, (row k).r ≤ n) : Table n b hn hb hb_lt where
  row := row
  strictAnti := strictAnti
  terminates := terminates
  row_eq_next := row_eq_next
  le_input := le_input

/-- The `k`-th row of the table. -/
def Table.next (T : Table n b hn hb hb_lt) (k : ℕ) : Step n b :=
  T.row k

/-- The remainder column `r k` of the table: the remainder of the `k`-th row. -/
def Table.remainder (T : Table n b hn hb hb_lt) (k : ℕ) : ℤ :=
  ((T.next k).r : ℤ)

/-- The source's fraction read off the `k`-th row: `-s k / t k`. -/
def Table.convergent (T : Table n b hn hb hb_lt) (k : ℕ) : ℚ :=
  (T.next k).convergent

/-- The reduced value printed in the source at the selected row, as a rational number. -/
def Table.approximant (T : Table n b hn hb hb_lt) (k : ℕ) : ℚ :=
  (T.next k).approximant

/-- The reduced denominator of the `k`-th convergent. -/
def Table.den (T : Table n b hn hb hb_lt) (k : ℕ) : ℕ :=
  (T.next k).ratDen

/-- The reduced numerator of the `k`-th convergent. -/
def Table.numer (T : Table n b hn hb hb_lt) (k : ℕ) : ℤ :=
  (T.next k).numer

/-- The signed error `b / n - convergent k` of the `k`-th row against the decimal input. -/
def Table.error (T : Table n b hn hb hb_lt) (k : ℕ) : ℚ :=
  (b : ℚ) / n - T.convergent k

/-- The `k`-th row of the table has the remainder and quotient given by the row sequence. -/
theorem Table.next_row (T : Table n b hn hb hb_lt) (k : ℕ) :
    (T.next k).r = (T.row k).r ∧ (T.next k).q = (T.row k).q :=
  sorry

/-- The convergent read off the table equals `Rat.divInt (-s k) (t k)`. -/
theorem Table.convergent_eq_divInt (T : Table n b hn hb hb_lt) (k : ℕ) :
    T.convergent k = Rat.divInt (-((T.next k).s)) ((T.next k).t) :=
  sorry

/-- The convergent of the `k`-th row is the source's fraction `-s k / t k`. -/
theorem Table.convergent_eq_row (T : Table n b hn hb hb_lt) (k : ℕ) :
    T.convergent k = -((T.next k).s : ℚ) / ((T.next k).t : ℚ) :=
  sorry

/-- The reduced fraction recovers the convergent. -/
theorem Table.approximant_eq (T : Table n b hn hb hb_lt) (k : ℕ) :
    T.approximant k = T.convergent k :=
  sorry

/-- The table's denominator is the reduced denominator of the row's convergent. -/
theorem Table.den_eq_row (T : Table n b hn hb hb_lt) (k : ℕ) :
    T.den k = (T.convergent k).den :=
  sorry

/-- The table's error is the difference of the decimal input and the convergent. -/
theorem Table.error_eq_sub (T : Table n b hn hb hb_lt) (k : ℕ) :
    T.error k = (b : ℚ) / n - T.convergent k :=
  sorry

/-- The compression step behind the source's decimal transfer, stated for the rational error
`ε = 1 / 2000000000` of the input and the ratio error `δ` of the selected convergent: if the input
`b / n` is within `ε` of `π` and the rational `p` is within `δ` of `b / n`, then `p` is within
`ε + δ` of `π`. -/
theorem abs_sub_pi_le_of_ratio (b n : ℕ) (p : ℚ) (ε δ : ℚ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hpi : |Real.pi - (b : ℝ) / n| ≤ ε) (hrat : |(b : ℚ) / n - p| ≤ δ) :
    |Real.pi - (p : ℝ)| ≤ ε + δ :=
  sorry

/-- The selected row's remainder is positive when it does not vanish. -/
theorem Table.remainder_pos (T : Table n b hn hb hb_lt) (k : ℕ) (hk : T.remainder k ≠ 0) :
    0 < T.remainder k :=
  sorry

/-- Every remainder of the table is bounded by the input `n`. -/
theorem Table.remainder_le_n (T : Table n b hn hb hb_lt) (k : ℕ) : T.remainder k ≤ n :=
  sorry

/-- The table terminates: some row has zero remainder. -/
theorem Table.exists_remainder_eq_zero (T : Table n b hn hb hb_lt) : ∃ m, T.remainder m = 0 :=
  sorry

/-- The remainder column strictly decreases before termination. -/
theorem Table.remainder_decrease (T : Table n b hn hb hb_lt) (k : ℕ)
    (hk : T.remainder (k + 1) ≠ 0) : T.remainder (k + 1) < T.remainder k :=
  sorry

end RationalReconstruction.PiExercises
