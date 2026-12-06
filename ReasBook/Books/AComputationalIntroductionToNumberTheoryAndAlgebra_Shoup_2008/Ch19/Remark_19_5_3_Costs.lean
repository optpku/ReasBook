/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_1_Setup
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Size

open Filter Asymptotics
open scoped Topology

/-!
# Arithmetic-cost carrier for the standard finite-field representations (`Remark 19.5.3`, clause 2)

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 540. Lean references include `Nat.size`.





This module owns the reusable, `Type`-valued cost carrier `StandardFiniteFieldRepresentationCosts`
for that claim, mirroring the chapter's cost-carrier convention (`Ch17.Remark_17_1_2_Costs`,
`Ch18.Remark_18_7_2_MinPolyCosts`): it records the source's explicit data — the
characteristic `p`, exponent `w`, cardinality `q`, and the arithmetic running time as a function of
`len(q)` — together
with the `Prop`-valued `=O[atTop]` certificate for the source's `O(len(q)^2)` bound. The structure
floor `mkStandardFiniteFieldRepresentationCosts`, its unfolding companions, the clause projection
`arith_bigO`, and the `_spec`/`_iff` bundles are the companion API consumed by the source-facing
entry of `Ch19/Remark_19_5_3.lean`.

## Translation

* `p`, `w`, `q` are explicit natural-number fields (the source's inputs available to algorithms),
  not typeclass search targets; `arithTime` is the run time of the standard-representation
  arithmetic operations, a function of the source's `len(q)`.
* The ambient field hypotheses `Field F`, `Finite F`, `CharP F p` stay typeclass assumptions, the
  same surface as `Ch19.FiniteFieldComputationModel`.
* The source's `O(len(q)^2)` is the record's `Prop` field `arith_bigO`, i.e.
  `arithTime =O[atTop] fun n ↦ (n : ℝ)^2`; only this `Prop` obligation is `sorry` debt, while
  every datum (`p`, `w`, `q`, `arithTime`) is explicit `Type`-valued data.
* The function `lenVec : ℕ → ℕ` records the source's reading `len(q) = Nat.size q`; it is data,
  not a typeclass, since a caller may choose a different size function.
-/

public section

namespace Ch19

universe u

variable {p w : ℕ} {F : Type u} [Field F] [Finite F] [CharP F p]

/-- The arithmetic-cost carrier of `Remark 19.5.3`: the standard representation of a finite field
`F` of characteristic `p` and cardinality `q = p ^ w` together with the source's explicit data —
the numbers `p`, `w`, `q`, the size function `len` (here `Nat.size`), and the arithmetic running
time as a function of `len(q)` — plus the `Prop`-valued certificate `arith_bigO` for the source's
`O(len(q)^2)` bound. The natural-number fields `p`, `w`, `q` and the functions `lenVec`, `arithTime`
record the source's concrete data; only the `IsBigO` certificate is proof debt. Instances for `F`
are supplied by the declaration's own typeclass binders, so no instance declaration or registration
refers to this structure. -/
structure StandardFiniteFieldRepresentationCosts (p w : ℕ) (F : Type u) [Field F] [Finite F]
    [CharP F p] where
  /-- The source's `q`: the cardinality of the finite field `F`. -/
  q : ℕ
  /-- The source's standing condition `q = p ^ w`: the cardinality is the `w`-th power of the
  characteristic. -/
  cardinality_eq_pow : q = p ^ w
  /-- The source's `len`: the integer bit length `Nat.size` on the size parameter of the cost
  estimate. -/
  lenVec : ℕ → ℕ
  /-- The source's `len(q) = Nat.size q`, recorded against the carrier's own cardinality `q`. -/
  lenVec_eq : lenVec q = Nat.size q
  /-- The running time of the standard-representation arithmetic operations in `F`, as a function of
  `len(q)`. -/
  arithTime : ℕ → ℝ
  /-- The source's "arithmetic operations in `F` … take time `O(len(q)^2)`": the arithmetic
  running time is big-`O` of the quadratic bound `n ↦ n^2`. -/
  arith_bigO : arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)

/-- Structure floor for `StandardFiniteFieldRepresentationCosts`: a visible, meaningful constructor
building the `Remark 19.5.3` cost carrier from the source's explicit data — the characteristic
`p`, the exponent `w`, the cardinality `q`, the proof `q = p ^ w`, and the size function `len`
with its reading `len q = Nat.size q`, the arithmetic running-time function, and the `O(len(q)^2)`
certificate. No instance declaration or registration mentions
`StandardFiniteFieldRepresentationCosts`; the carrier is passed as an explicit parameter. -/
noncomputable def mkStandardFiniteFieldRepresentationCosts (p w : ℕ) (F : Type u) [Field F]
    [Finite F] [CharP F p] (q : ℕ) (hq : q = p ^ w) (lenVec : ℕ → ℕ)
    (hlen : lenVec q = Nat.size q) (arithTime : ℕ → ℝ)
    (harith : arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) :
    StandardFiniteFieldRepresentationCosts p w F where
  q := q
  cardinality_eq_pow := hq
  lenVec := lenVec
  lenVec_eq := hlen
  arithTime := arithTime
  arith_bigO := harith

/-- Companion unfolding equation for the structure floor: the cardinality of
`mkStandardFiniteFieldRepresentationCosts p w F q hq lenVec hlen arithTime harith` is the supplied
`q`. -/
theorem mkStandardFiniteFieldRepresentationCosts_q (p w : ℕ) (F : Type u) [Field F] [Finite F]
    [CharP F p] (q : ℕ) (hq : q = p ^ w) (lenVec : ℕ → ℕ) (hlen : lenVec q = Nat.size q)
    (arithTime : ℕ → ℝ) (harith : arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) :
    (mkStandardFiniteFieldRepresentationCosts p w F q hq lenVec hlen arithTime harith).q = q :=
  sorry

/-- Companion unfolding equation for the structure floor: the arithmetic running time of
`mkStandardFiniteFieldRepresentationCosts …` is exactly the supplied function. -/
theorem mkStandardFiniteFieldRepresentationCosts_arithTime (p w : ℕ) (F : Type u) [Field F]
    [Finite F] [CharP F p] (q : ℕ) (hq : q = p ^ w) (lenVec : ℕ → ℕ)
    (hlen : lenVec q = Nat.size q) (arithTime : ℕ → ℝ)
    (harith : arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) :
    (mkStandardFiniteFieldRepresentationCosts p w F q hq lenVec hlen arithTime
        harith).arithTime = arithTime :=
  sorry

/-- Clause projection for `Remark 19.5.3`: for any cost carrier `C`, the arithmetic running time is
big-`O` of `n ↦ n^2`, the source's `O(len(q)^2)` for the standard-representation arithmetic
operations in `F`. -/
theorem StandardFiniteFieldRepresentationCosts.arith_bigO_field
    (C : StandardFiniteFieldRepresentationCosts p w F) :
    C.arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  sorry

/-- Companion projection: the carrier's cardinality satisfies the source's standing condition
`q = p ^ w`. -/
theorem StandardFiniteFieldRepresentationCosts.cardinality_eq_pow_field
    (C : StandardFiniteFieldRepresentationCosts p w F) : C.q = p ^ w :=
  sorry

/-- Companion projection: the carrier's size parameter reads the source's `len(q) = Nat.size q`. -/
theorem StandardFiniteFieldRepresentationCosts.lenVec_eq_field
    (C : StandardFiniteFieldRepresentationCosts p w F) : C.lenVec C.q = Nat.size C.q :=
  sorry

/-- The multi-condition spec bundle of the `Remark 19.5.3` cost carrier: `C` has `C.q = p ^ w` (the
source's standing condition), reads `C.lenVec C.q = Nat.size C.q` (the source's `len`), and its
arithmetic running time is `O(len(q)^2)` (the source's cost estimate). Together these expose the
source's defining clauses for the carrier's arithmetic-cost data. -/
theorem StandardFiniteFieldRepresentationCosts.spec
    (C : StandardFiniteFieldRepresentationCosts p w F) :
    C.q = p ^ w ∧ C.lenVec C.q = Nat.size C.q ∧
      C.arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  sorry

/-- Characterisation of the cardinality data of the `Remark 19.5.3` cost carrier: a number `q`
occurs as the cardinality of some cost carrier exactly when `q = p ^ w`, the source's standing
condition. This mirrors the `_iff` spec of the §20 model
(`Ch19.mkFiniteFieldComputationModel_iff`). It constrains only the constructible datum `q`: the
companion `mkStandardFiniteFieldRepresentationCosts_arithTime_iff` and
`mkStandardFiniteFieldRepresentationCosts_lenVec_iff` recover the arithmetic running time and size
function under their own `O(len(q)^2)` and `len q = Nat.size q` hypotheses, which admit no
unconditional reverse construction. -/
theorem mkStandardFiniteFieldRepresentationCosts_iff (p w : ℕ) (F : Type u) [Field F] [Finite F]
    [CharP F p] (q : ℕ) :
    (∃ C : StandardFiniteFieldRepresentationCosts p w F, C.q = q) ↔ q = p ^ w :=
  sorry

/-- Characterisation of the arithmetic-running-time data of the `Remark 19.5.3` cost carrier: a
function `arithTime` occurs as the arithmetic running time of some cost carrier exactly when it
meets the source's `O(len(q)^2)` bound, i.e. `arithTime =O[atTop] fun n ↦ (n : ℝ)^2`. The reverse
direction is the structure floor applied to the supplied cost datum alongside the `O(len(q)^2)`
certificate. -/
theorem mkStandardFiniteFieldRepresentationCosts_arithTime_iff (p w : ℕ) (F : Type u) [Field F]
    [Finite F] [CharP F p] (q : ℕ) (hq : q = p ^ w) (arithTime : ℕ → ℝ) :
    (∃ C : StandardFiniteFieldRepresentationCosts p w F, C.arithTime = arithTime) ↔
      arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  sorry

/-- Characterisation of the size-function data of the `Remark 19.5.3` cost carrier: a function
`lenVec` occurs as the size function of some cost carrier exactly when it reads the source's
`len(q) = Nat.size q` at the carrier's cardinality `q`. The reverse direction is the structure floor
applied to the supplied size function and its `len q = Nat.size q` reading. -/
theorem mkStandardFiniteFieldRepresentationCosts_lenVec_iff (p w : ℕ) (F : Type u) [Field F]
    [Finite F] [CharP F p] (q : ℕ) (hq : q = p ^ w) (lenVec : ℕ → ℕ) :
    (∃ C : StandardFiniteFieldRepresentationCosts p w F, C.lenVec = lenVec) ↔
      lenVec q = Nat.size q :=
  sorry

end Ch19

-- Canonical anchors for this cost carrier: the asymptotic vocabulary, the chapter's `len` and the
-- new cost surface.
#check Asymptotics.IsBigO
#check Nat.size
#check Ch19.StandardFiniteFieldRepresentationCosts
#check Ch19.mkStandardFiniteFieldRepresentationCosts

end
