/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1_Digits
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation

/-!
# Example 4.7.1 (source §4.6.1, Example 4.5): Bob recovers `z = 511 / 710`

Source passage (Shoup, §4.6.1, printed p.94):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 112.







## Formalization map

This is the concrete worked instance of Algorithm 4.7.2, so the reusable owners are imported rather
than rebuilt:

* Alice's input pair `(s, t) = (511, 710)` and the digit-count `k = 7`; the received digit string
  `7, 1, 9, 7, 1, 8, 3` is clause (1), stated against the digit owner
  `digits 511 710 i = ⌊10 ^ i * 511 / 710⌋ % 10` of `Ch4.Remark_4_7_1_Digits`.
* Bob's step-1 data `n = 10 ^ 7` and `b = 7197183` are clauses (2) and (3), expressed through the
  projection `example_4_7_1_n` derived from the stored digit count `k = 7` and through
  `example_4_7_1.b = digitsValue 511 710 7`.
* The EEA table of Fig. 4.1 is owned by the `Fin 18` columns `example_4_7_1_r`, `example_4_7_1_s`,
  `example_4_7_1_t`, which are exactly the rows printed in the source (no invented extension
  beyond row 17); the bundled owner `Example_4_7_1` packages them with the source's upper bound
  `M = 1000` and the threshold index `j = 10`, and `example_4_7_1` is its concrete value.
* Clause (4) records the source's threshold selection `r* = 1000`, `j = 10` through the stored
  threshold fields `h_j`, `j_min` of `Example_4_7_1`.
* Clauses (5) and (6) are the read-off values `s' = 511` and `t' = -710` via
  `Example_4_7_1.s'` / `.t'`, i.e. the table entries `s 10` and `t 10`.
* Clause (7) is Bob's output, the source's `z = -s' / t' = 511 / 710`, through
  `Example_4_7_1.value` (the project's `Rat.divInt` convention).

Every datum (`M`, `k`, `b`, the printed table rows, `j`) is explicit and concrete; only
`Prop`-valued proof obligations (the Bézout identity on the printed rows and the threshold
specification) are deferred with `sorry`. Statements only: every theorem body is `:= sorry`.
-/

public section

namespace RationalReconstruction

/-- The remainder column `r i` of Fig. 4.1 of the source, `i = 0, …, 17`. This is a literal
`Fin 18` table of the printed rows; there is no invented value beyond row 17. The trailing
`| ⟨_, _⟩ => 0` is a totality artifact of matching on `Fin 18` and is never reached. -/
def example_4_7_1_r : Fin 18 → ℤ
  | ⟨0, _⟩ => 10000000
  | ⟨1, _⟩ => 7197183
  | ⟨2, _⟩ => 2802817
  | ⟨3, _⟩ => 1591549
  | ⟨4, _⟩ => 1211268
  | ⟨5, _⟩ => 380281
  | ⟨6, _⟩ => 70425
  | ⟨7, _⟩ => 28156
  | ⟨8, _⟩ => 14113
  | ⟨9, _⟩ => 14043
  | ⟨10, _⟩ => 70
  | ⟨11, _⟩ => 43
  | ⟨12, _⟩ => 27
  | ⟨13, _⟩ => 16
  | ⟨14, _⟩ => 11
  | ⟨15, _⟩ => 5
  | ⟨16, _⟩ => 1
  | ⟨17, _⟩ => 0
  | ⟨_, _⟩ => 0

/-- The coefficient column `s i` of Fig. 4.1 of the source, `i = 0, …, 17` (printed rows
only; the final match is unreachable). -/
def example_4_7_1_s : Fin 18 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -2
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => -5
  | ⟨6, _⟩ => 18
  | ⟨7, _⟩ => -95
  | ⟨8, _⟩ => 208
  | ⟨9, _⟩ => -303
  | ⟨10, _⟩ => 511
  | ⟨11, _⟩ => -102503
  | ⟨12, _⟩ => 103014
  | ⟨13, _⟩ => -205517
  | ⟨14, _⟩ => 308531
  | ⟨15, _⟩ => -514048
  | ⟨16, _⟩ => 1336627
  | ⟨17, _⟩ => -7197183
  | ⟨_, _⟩ => 0

/-- The coefficient column `t i` of Fig. 4.1 of the source, `i = 0, …, 17` (printed rows
only; the final match is unreachable). -/
def example_4_7_1_t : Fin 18 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => -4
  | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => -25
  | ⟨7, _⟩ => 132
  | ⟨8, _⟩ => -289
  | ⟨9, _⟩ => 421
  | ⟨10, _⟩ => -710
  | ⟨11, _⟩ => 142421
  | ⟨12, _⟩ => -143131
  | ⟨13, _⟩ => 285552
  | ⟨14, _⟩ => -428683
  | ⟨15, _⟩ => 714235
  | ⟨16, _⟩ => -1857153
  | ⟨17, _⟩ => 10000000
  | ⟨_, _⟩ => 0

/-- Bézout identity of Fig. 4.1 of the source on the printed rows `i = 0, …, 17`:
`r i = 10 ^ 7 * s i + 7197183 * t i`. This is a `Prop`-valued proof obligation. -/
theorem example_4_7_1_identity (i : Fin 18) :
    example_4_7_1_r i
      = 10 ^ 7 * example_4_7_1_s i + 7197183 * example_4_7_1_t i :=
  sorry

/-- Example 4.7.1 (1): the concrete data of Bob's run of the extended Euclidean algorithm on
`n = 10 ^ 7`, `b = 7197183`, namely the Fig. 4.1 table together with the first remainder meeting
the threshold `r* = 1000` at `j = 10`. The bundled owner stores the source's denominator bound
`M = 1000`, the digit count `k = 7`, the integer `b = 7197183`, the printed rows
`example_4_7_1_r`, `example_4_7_1_s`, `example_4_7_1_t` of `Fin 18`, and the index `j = 10`. The
`Prop`-valued fields `h_k`, `h_M`, `h_b`, `h_identity`, `h_j`, `j_min` are proof debt; all table
data is explicit and
confined to the printed rows. -/
structure Example_4_7_1 where
  /-- The source's upper bound `M = 1000` on the denominator `t` of `z = s / t`. -/
  M : ℕ
  /-- The source's number `k = 7` of high-order digits Alice gives to Bob. -/
  k : ℕ
  /-- The source's hypothesis `k ≥ 1`. -/
  h_k : 1 ≤ k
  /-- The source's hypothesis `M = 1000` on the denominator bound, with `2 * M ^ 2 < 10 ^ k`. -/
  h_M : 2 * M ^ 2 < 10 ^ k
  /-- The source's step-1 integer `b = 7197183`. -/
  b : ℕ
  /-- The Fig. 4.1 remainder column on the printed rows `i = 0, …, 17`. -/
  r : Fin 18 → ℤ
  /-- The Fig. 4.1 coefficient column `s i` on the printed rows `i = 0, …, 17`. -/
  s : Fin 18 → ℤ
  /-- The Fig. 4.1 coefficient column `t i` on the printed rows `i = 0, …, 17`. -/
  t : Fin 18 → ℤ
  /-- The source's hypothesis `0 < b` on Bob's integer `b = 7197183`. -/
  h_b : 0 < b
  /-- The Bézout identity `r i = 10 ^ 7 * s i + 7197183 * t i` on the printed rows. -/
  h_identity : ∀ i, r i = 10 ^ 7 * s i + 7197183 * t i
  /-- The source's threshold index `j = 10`. -/
  j : Fin 18
  /-- The source's threshold claim `r j ≤ r* = M`. -/
  h_j : r j ≤ (M : ℤ)
  /-- The source's minimality claim: every printed row whose remainder meets the threshold is at
  least `j`. -/
  j_min : ∀ i, r i ≤ (M : ℤ) → j ≤ i

/-- The structure floor for `Example_4_7_1`: the concrete Fig. 4.1 data of the source, with
`M = 1000`, `k = 7`, `b = 7197183`, the printed rows `example_4_7_1_r`, `example_4_7_1_s`,
`example_4_7_1_t`, and the threshold index `j = 10`. The `Prop`-valued fields `h_k`, `h_M`, `h_b`,
`h_identity`, `h_j`, `j_min` are proof debt. -/
def example_4_7_1 : Example_4_7_1 where
  M := 1000
  k := 7
  h_k := sorry
  h_M := sorry
  b := 7197183
  r := example_4_7_1_r
  s := example_4_7_1_s
  t := example_4_7_1_t
  h_b := sorry
  h_identity := example_4_7_1_identity
  j := 10
  h_j := sorry
  j_min := sorry

/-- The source's read-off coefficient `s' := s j` at the threshold index `j = 10`. -/
def Example_4_7_1.s' (E : Example_4_7_1) : ℤ :=
  E.s E.j

/-- The source's read-off coefficient `t' := t j` at the threshold index `j = 10`. -/
def Example_4_7_1.t' (E : Example_4_7_1) : ℤ :=
  E.t E.j

/-- The source's step-3 output `z = -s' / t' = -s j / t j`, using the project's `Rat.divInt`
sign convention. -/
def Example_4_7_1.value (E : Example_4_7_1) : ℚ :=
  Rat.divInt (-(E.s')) E.t'

/-- Bridge of the example's output to the source's `-s' / t'` with rational division. -/
theorem Example_4_7_1.value_eq_neg_div (E : Example_4_7_1) :
    E.value = -(E.s' : ℚ) / (E.t' : ℚ) :=
  sorry

/-- Example 4.7.1 (3): Alice tells Bob the high-order seven digits of `z = 511 / 710`. In the
source's order these are `7, 1, 9, 7, 1, 8, 3`, i.e. `zᵢ = digits 511 710 i` for
`i = 1, …, 7`. -/
theorem example_4_7_1_digits :
    (fun i : Fin 7 ↦ digits 511 710 (i.1 + 1)) = ![7, 1, 9, 7, 1, 8, 3] :=
  sorry

/-- Example 4.7.1 (4): Bob computes `n = 10 ^ 7`, the source's `n = 10 ^ 7`. -/
theorem example_4_7_1_n : 10 ^ example_4_7_1.k = 10 ^ 7 :=
  sorry

/-- Example 4.7.1 (5): Bob computes `b = 7197183`, the integer formed from the received digits,
which is the truncated scaled value `digitsValue 511 710 7 = ⌊10 ^ 7 * 511 / 710⌋`. -/
theorem example_4_7_1_b : example_4_7_1.b = digitsValue 511 710 7 :=
  sorry

/-- Example 4.7.1 (6): the first `rⱼ` of the Fig. 4.1 table that meets the threshold `r* = 1000`
is at `j = 10`, i.e. `(example_4_7_1.r 10 : ℤ) = 70`, `70 ≤ 1000`, and every printed row `i`
whose remainder meets the threshold satisfies `10 ≤ i`. -/
theorem example_4_7_1_threshold :
    example_4_7_1.r 10 = 70
      ∧ (∀ i, example_4_7_1.r i ≤ (1000 : ℤ) → (10 : Fin 18) ≤ i) :=
  sorry

/-- Example 4.7.1 (7): Bob reads off `s' = s 10 = 511` at the threshold index `j = 10`. -/
theorem example_4_7_1_s' : example_4_7_1.s' = 511 :=
  sorry

/-- Example 4.7.1 (8): Bob reads off `t' = t 10 = -710` at the threshold index `j = 10`. -/
theorem example_4_7_1_t' : example_4_7_1.t' = -710 :=
  sorry

/-- Example 4.7.1 (9): Bob's output `z = -s' / t' = 511 / 710`, the recovery of Alice's rational
number from its high-order digits. -/
theorem example_4_7_1_recovery : example_4_7_1.value = (511 : ℚ) / 710 :=
  sorry

end RationalReconstruction

-- Canonical anchors for this item: the imported owners this example instantiates, and the concrete
-- data and read-off statements introduced above.
#check RationalReconstruction.example_4_7_1_r
#check RationalReconstruction.example_4_7_1_s
#check RationalReconstruction.example_4_7_1_t
#check RationalReconstruction.example_4_7_1_identity
#check RationalReconstruction.Example_4_7_1
#check RationalReconstruction.example_4_7_1
#check RationalReconstruction.example_4_7_1_digits
#check RationalReconstruction.example_4_7_1_n
#check RationalReconstruction.example_4_7_1_b
#check RationalReconstruction.example_4_7_1_threshold
#check RationalReconstruction.example_4_7_1_s'
#check RationalReconstruction.example_4_7_1_t'
#check RationalReconstruction.example_4_7_1_recovery
#check RationalReconstruction.Example_4_7_1.s'
#check RationalReconstruction.Example_4_7_1.t'
#check RationalReconstruction.Example_4_7_1.value
#check digits
#check digitsValue

end
