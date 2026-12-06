/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_6_1_Eea
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Extended-Euclid trace data in `F[X]` (foundation for `Exercise 17.2.1`)

Shoup §17.3 (Theorem 17.2 and Theorem 17.4) describes the extended Euclidean algorithm on inputs
`f, h ∈ F[X]` through the remainder column `r i`, the quotient column `q i` and the Bézout
coefficient columns `s i`, `t i`, for `i = 0, …, λ + 1`, with the division step
`r i = r (i+1) · q (i+1) + r (i+2)`.

This module owns the concrete trace datum `PolynomialEuclid.Trace` together with its constructor
`mkTrace` and the rescaling/invariant operations used by the polynomial analogues of
Shoup's integer Exercises 4.2, 4.3, 4.4, 4.5 and 4.8: the divided-run interface `DividedTrace`
with its column read-offs, exact-quotient `divExact` and quotient law, the per-column
divisibility read-off `col_dvd`, and the row-degree bound `row_degree_bound`.

In the `G`-indexed presentation of `Theorem 17.2`, the source's `r 0 = f` is stored as `G.f` and
`r 1 = h` as `G.g`, so the structural laws are
`row_succ : G.r (i + 1) = G.r i %ₘ G.r (i - 1)` for `i ≤ G.lam` and the Bézout law for
`i ≤ G.lam + 1`. All of `f`, `g`, `r`, `q`, `s`, `t` and `lam` are concrete data; the step,
quotient and Bézout laws are `Prop` fields, so only their proofs are deferred. The monic gcd
normalization of Theorem 17.4(i) is standalone API `monic_gcd`, not an input law of `Trace`.
-/

public section

open Polynomial

namespace PolynomialEuclid

universe u

variable {F : Type u} [Field F]

/-- The extended Euclid table `EEA(f, g)` for `f, g ∈ F[X]` with `deg(f) ≥ deg(g)`: the
remainder column `r`, the quotient column `q`, the Bézout columns `s`, `t` and the number `lam` of
division steps of Shoup Theorem 17.2, together with the source's column laws. -/
structure Trace (F : Type u) [Field F] where
  /-- The first input `f ∈ F[X]` of the Euclidean algorithm, with `deg(f) ≥ deg(g)`. -/
  f : F[X]
  /-- The second input `g ∈ F[X]` of the Euclidean algorithm, with `deg(f) ≥ deg(g)`. -/
  g : F[X]
  /-- The hypothesis `deg(f) ≥ deg(g)` on the inputs. -/
  degree_ge : g.degree ≤ f.degree
  /-- The source's nondegeneracy `f ≠ 0`, ensuring the terminal remainder `r λ` is nonzero and
  hence monic. -/
  f_ne_zero : f ≠ 0
  /-- The remainder column `r i`, with `r 0 = f` and `r 1 = g`. -/
  r : ℕ → F[X]
  /-- The quotient column `q i` of the divisions `r (i-1) = r i · q i + r (i+1)`. -/
  q : ℕ → F[X]
  /-- The first Bézout coefficient column `s i`. -/
  s : ℕ → F[X]
  /-- The second Bézout coefficient column `t i`. -/
  t : ℕ → F[X]
  /-- The source's `λ`: the number of division steps, so the table has indices `0, …, λ + 1`. -/
  lam : ℕ
  /-- The source's `r 0 = f`. -/
  r_zero : r 0 = f
  /-- The source's `r 1 = g`. -/
  r_one : r 1 = g
  /-- Division uses r(i−1) as dividend and r(i) as divisor. -/
  row_succ : ∀ i, 1 ≤ i → i ≤ lam → (r (i + 1)).degree < (r i).degree
  r_last_ne_zero : r lam ≠ 0
  lam_zero_iff : lam = 0 ↔ g = 0
  /-- The source's quotient law `r (i-1) = r i · q i + r (i+1)`. -/
  div_eq : ∀ i, 1 ≤ i → i ≤ lam → r (i - 1) = r i * q i + r (i + 1)
  /-- The source's `s 0 = 1` and `t 0 = 0`. -/
  s_zero : s 0 = 1
  /-- The source's `s 1 = 0`. -/
  s_one : s 1 = 0
  /-- The source's `t 0 = 0`. -/
  t_zero : t 0 = 0
  /-- The source's `t 1 = 1`. -/
  t_one : t 1 = 1
  /-- The source's recurrence `s (i+1) = s (i-1) - q i * s i`. -/
  s_rec : ∀ i, 1 ≤ i → i ≤ lam → s (i + 1) = s (i - 1) - q i * s i
  /-- The source's recurrence `t (i+1) = t (i-1) - q i * t i`. -/
  t_rec : ∀ i, 1 ≤ i → i ≤ lam → t (i + 1) = t (i - 1) - q i * t i
  /-- The source's Bézout identity `f · s i + g · t i = r i` of Theorem 17.4(i). -/
  bezout : ∀ i, i ≤ lam + 1 → f * s i + g * t i = r i
  /-- The last nonzero remainder is `0` at the index `λ + 1`: the source's `r (λ+1) = 0`. -/
  r_terminal : r (lam + 1) = 0

/-- Structure floor for `Trace`: build an extended Euclid trace from the degree hypothesis, the
nondegeneracy `f ≠ 0`, the four columns, the step count
`λ`, and the source's column laws. No instance declaration or registration mentions `Trace`. -/
noncomputable def mkTrace (f g : F[X]) (degree_ge : g.degree ≤ f.degree)
    (f_ne_zero : f ≠ 0) (r q s t : ℕ → F[X])
    (lam : ℕ) (r_zero : r 0 = f) (r_one : r 1 = g)
    (row_succ : ∀ i, 1 ≤ i → i ≤ lam → (r (i + 1)).degree < (r i).degree)
    (r_last_ne_zero : r lam ≠ 0) (lam_zero_iff : lam = 0 ↔ g = 0)
    (div_eq : ∀ i, 1 ≤ i → i ≤ lam → r (i - 1) = r i * q i + r (i + 1))
    (s_zero : s 0 = 1) (s_one : s 1 = 0) (t_zero : t 0 = 0) (t_one : t 1 = 1)
    (s_rec : ∀ i, 1 ≤ i → i ≤ lam → s (i + 1) = s (i - 1) - q i * s i)
    (t_rec : ∀ i, 1 ≤ i → i ≤ lam → t (i + 1) = t (i - 1) - q i * t i)
    (bezout : ∀ i, i ≤ lam + 1 → f * s i + g * t i = r i)
    (r_terminal : r (lam + 1) = 0) : Trace F :=
  { f := f, g := g, degree_ge := degree_ge,
    f_ne_zero := f_ne_zero,
    r := r, q := q, s := s, t := t, lam := lam,
    r_zero := r_zero, r_one := r_one, row_succ := row_succ,
    r_last_ne_zero := r_last_ne_zero, lam_zero_iff := lam_zero_iff, div_eq := div_eq,
    s_zero := s_zero, s_one := s_one, t_zero := t_zero, t_one := t_one,
    s_rec := s_rec, t_rec := t_rec, bezout := bezout, r_terminal := r_terminal }

/-- The constructor equation for `mkTrace`: the input polynomials, columns and step count are those
supplied to `mkTrace`. -/
theorem mkTrace_f (G : Trace F) :
    (mkTrace G.f G.g G.degree_ge G.f_ne_zero G.r G.q G.s G.t G.lam
      G.r_zero G.r_one G.row_succ G.r_last_ne_zero G.lam_zero_iff G.div_eq G.s_zero G.s_one G.t_zero G.t_one G.s_rec G.t_rec
      G.bezout G.r_terminal).f = G.f := sorry

/-- Monic normalization of the terminal gcd: the last nonzero remainder is
`r λ = C (r λ).leadingCoeff * gcd f g`, the source's Theorem 17.4(i) convention that the gcd
carries the monic unit. -/
theorem monic_gcd (G : Trace F) : G.r G.lam = C (G.r G.lam).leadingCoeff * gcd G.f G.g := sorry

/-- The division reading of the trace: for `1 ≤ i ≤ λ`, the source's identity `r (i-1) = r i ·
q i + r (i+1)` holds, so the quotient column reproduces the division step. -/
theorem div_eq' (G : Trace F) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ G.lam) :
    G.r (i - 1) = G.r i * G.q i + G.r (i + 1) := sorry

/-- Row-degree discipline of the trace: for `0 ≤ i ≤ λ + 1` the row `r i` of a trace with
`deg(f) ≥ deg(g)` has degree at most `deg(f)`; the row-degree bound underlying the cost analysis
of the polynomial Euclidean algorithm. -/
theorem row_degree_bound (G : Trace F) {i : ℕ} (hi : i ≤ G.lam + 1) :
    (G.r i).degree ≤ G.f.degree :=
  sorry

/-- Read-off of the source's input data from the trace: `r 0 = f`, `r 1 = g`, the nontriviality `f =
0 ∨ g ≠ 0`, and the nondegeneracy `f ≠ 0` of §17.3. -/
theorem Trace.f_g_eq (G : Trace F) :
    G.r 0 = G.f ∧ G.r 1 = G.g ∧ (G.f = 0 ∨ G.g ≠ 0) ∧ G.f ≠ 0 := sorry

/-- The degree hypothesis of the trace: `deg(g) ≤ deg(f)`, the source's `deg(g) ≥ deg(h)`
assumption on the two inputs of Euclid's algorithm. -/
theorem degree_le (G : Trace F) : G.g.degree ≤ G.f.degree := sorry

/-- Divisor read-off: if a polynomial `d` divides every row `r i` of the trace, then `d` divides the
inputs `f = r 0` and `g = r 1` of the Euclidean algorithm. -/
theorem col_dvd (G : Trace F) {d : F[X]} (hd : ∀ i, d ∣ G.r i) : d ∣ G.f ∧ d ∣ G.g :=
  sorry

/-- Shoup's exact quotient `a ÷ b` of `a` by `b`: the quotient of the Euclidean division of `a`
by `b` when `b ≠ 0`, and `0` when `b = 0`. -/
noncomputable def divExact [DecidableEq F] (a b : Polynomial F) : Polynomial F :=
  if hb : b = 0 then 0 else a / b

/-- Defining equation of `divExact`: for `b ≠ 0` it is the Euclidean quotient `a / b`. -/
theorem divExact_def [DecidableEq F] {a b : Polynomial F} (_hb : b ≠ 0) : divExact a b = a / b := sorry

/-- Defining equation of `divExact` at zero divisor: `divExact a 0 = 0`. -/
theorem divExact_zero [DecidableEq F] (a : Polynomial F) : divExact a 0 = 0 := sorry

/-- Exact divisibility by the quotient: when `b ∣ a` and `b ≠ 0`, `divExact a b * b = a`. -/
theorem divExact_mul [DecidableEq F] {a b : Polynomial F} (hb : b ≠ 0) (hdiv : b ∣ a) : divExact a b * b = a := sorry

/-- The trace of Euclid's algorithm on the exactly divided inputs `f / d`, `g / d`. The source's
rows `r i / d` and quotients `q ↾ i` are concrete data, together with the source's step count
`lam` and the Bézout columns `s`, `t` of the divided run; `H` carries the column laws of the run
on `f / d, g / d` as `Prop` fields. -/
structure DividedTrace (G : Trace F) (d : Polynomial F) where
  /-- The source's quotient sequence `q ↾ i` of the run on `f / d, g / d`. -/
  quot : ℕ → Polynomial F
  /-- The Bézout coefficient column `s i` of the run on `f / d, g / d`. -/
  s : ℕ → Polynomial F
  /-- The Bézout coefficient column `t i` of the run on `f / d, g / d`. -/
  t : ℕ → Polynomial F
  /-- The run on `f / d, g / d` is a trace on the divided inputs. -/
  run : Trace F
  /-- The first input of the divided run is `f / d`. -/
  run_f : run.f = G.f / d
  /-- The second input of the divided run is `g / d`. -/
  run_g : run.g = G.g / d
  /-- The remainder column of the divided run is the source's sequence `r i / d`. -/
  run_r : ∀ i, run.r i = G.r i / d
  /-- The quotient column of the divided run is the source's sequence `q ↾ i`. -/
  run_q : ∀ i, run.q i = quot i
  same_q : ∀ i, 1 ≤ i → i ≤ G.lam → quot i = G.q i
  /-- The Bézout column `s` of the divided run agrees with that of the trace. -/
  run_s : ∀ i, run.s i = s i
  /-- The Bézout column `t` of the divided run agrees with that of the trace. -/
  run_t : ∀ i, run.t i = t i
  /-- The divided run performs the same number `lam` of division steps. -/
  run_lam : run.lam = G.lam

/-- Structure floor for `DividedTrace`: build the run on `f / d, g / d` from its quotient and
Bézout columns, its trace, the column read-offs and the step count. The nondegeneracy `d ≠ 0`
needed for exact division is an explicit parameter. No instance declaration or registration
mentions `DividedTrace`. -/
noncomputable def mkDividedTrace (G : Trace F) (d : Polynomial F) (hd0 : d ≠ 0)
    (quot s t : ℕ → Polynomial F) (run : Trace F) (run_f : run.f = G.f / d)
    (run_g : run.g = G.g / d) (run_r : ∀ i, run.r i = G.r i / d)
    (run_q : ∀ i, run.q i = quot i)
    (same_q : ∀ i, 1 ≤ i → i ≤ G.lam → quot i = G.q i) (run_s : ∀ i, run.s i = s i) (run_t : ∀ i, run.t i = t i)
    (run_lam : run.lam = G.lam) : DividedTrace G d where
  quot := quot
  s := s
  t := t
  run := run
  run_f := run_f
  run_g := run_g
  run_r := run_r
  run_q := run_q
  same_q := same_q
  run_s := run_s
  run_t := run_t
  run_lam := run_lam

/-- The source's statement of the divided run's quotient, remainder and Bézout data: the run on
`f / d, g / d` has remainder sequence `r i / d` and step count `lam`, and computes quotient
sequence `q ↾` and coefficient sequences `s ↾`, `t ↾`. -/
theorem DividedTrace.spec (G : Trace F) (d : Polynomial F) (D : DividedTrace G d) :
    (∀ i, D.run.r i = G.r i / d) ∧ D.run.lam = G.lam ∧
      (∀ i, D.run.q i = D.quot i) ∧ (∀ i, D.run.s i = D.s i) ∧
        (∀ i, D.run.t i = D.t i) := sorry

/-- Read-off of the remainder relation of the divided run. -/
theorem DividedTrace.r_div (G : Trace F) (d : Polynomial F) (D : DividedTrace G d) (i : ℕ) :
    D.run.r i = G.r i / d := sorry

/-- Read-off of the step count of the divided run. -/
theorem DividedTrace.lam_eq (G : Trace F) (d : Polynomial F) (D : DividedTrace G d) :
    D.run.lam = G.lam := sorry

/-- The quotients of the divided run form a Euclidean-division sequence on the divided rows:
`divExact (r (i - 1) / d) (r i / d) = q ↾ i` for `1 ≤ i ≤ λ`, the source's quotient law
`q_i` expressed through exact division. Exact division needs `d ≠ 0` and a nonzero divisor
`r i / d`. -/
theorem DividedTrace.quot_divExact (G : Trace F) (d : Polynomial F) (D : DividedTrace G d)
    [DecidableEq F] {i : ℕ} (_hd0 : d ≠ 0) (h1 : 1 ≤ i) (hi : i ≤ G.lam) (hr : G.r i / d ≠ 0) :
    divExact (G.r (i - 1) / d) (G.r i / d) = D.quot i := sorry

/-- Division by a common divisor changes the remainder column. The
quotient and Bézout recurrences have the same coefficients. -/
theorem DividedTrace.bezout_terminal_eq (G : Trace F) (d : Polynomial F) (D : DividedTrace G d) :
    D.s (G.lam + 1) = G.s (G.lam + 1) ∧ D.t (G.lam + 1) = G.t (G.lam + 1) := sorry

end PolynomialEuclid

end
