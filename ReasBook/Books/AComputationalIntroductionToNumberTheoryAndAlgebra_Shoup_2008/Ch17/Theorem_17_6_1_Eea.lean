/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_2_3

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# The extended Euclid table `EEA(f, h)` for `f, h ∈ F[X]`

Shoup §17.5 ("Rational function reconstruction and applications") introduces, for polynomials
`g, h ∈ F[X]` with `deg(g) ≥ deg(h)` and `g ≠ 0`, the notation

`EEA(g, h) := (r i, s i, t i)_{i = 0}^{λ + 1}`,

where the columns `r i`, `s i`, `t i` are defined as in Theorem 17.4: `r` is the remainder column
of the extended Euclidean algorithm on `(g, h)`, and `s`, `t` are the Bézout coefficient columns
satisfying `g * s i + h * t i = r i` for every `i`. The table is the reusable datum underlying
Shoup Theorem 17.8 (rational function reconstruction) and its §17.5.1/§17.5.2 applications, so it
is owned here as the structure `PolynomialReconstruction.PolynomialEEA`.

This module is the item-local foundation of `Ch17/Theorem_17_6_1.lean`: it holds the table owner
`PolynomialEEA`, its structure-floor constructor `mkPolynomialEEA`, the threshold selection rule
`IsThreshold` (the source's "smallest index with `deg(r j) < r*`"), and the by-product read-off
`byProducts` (`r' := r j`, `s' := s j`, `t' := t j`). The columns are concrete data; the Bézout and
monic-normalization laws are `Prop` fields, so their proofs are the only deferred content. The file
imports prerequisites only and is imported by the source-facing target; it never imports the target.
-/

public section

open Polynomial

namespace PolynomialReconstruction

universe u

variable {F : Type u} [Field F]

/-- The canonical `NormalizedGCDMonoid F` structure on a field `F`, derived from its (unique)
factorization and its normalization `normUnit`, so that `gcd` and `lcm` are available on `F[X]`
via `Polynomial.normalizedGcdMonoid`. Mathlib deliberately exposes only `Nonempty
(NormalizationMonoid F)` for a field and adds no global `GCDMonoid F[X]` instance (diamond
avoidance in `Mathlib.RingTheory.Polynomial.Content`), so this named instance supplies the
missing canonical layer for the `gcd f h` appearing in the source's monic normalization. -/
noncomputable instance normalizedGCDMonoidOfField (F : Type u) [Field F] : NormalizedGCDMonoid F :=
  letI : NormalizationMonoid F := Classical.choice inferInstance
  UniqueFactorizationMonoid.toNormalizedGCDMonoid F

/-- The extended Euclid table `EEA(f, h) = (r i, s i, t i)_{i = 0}^{λ + 1}` of Shoup §17.5 for
polynomials `f, h ∈ F[X]`, with the source's input hypothesis `deg(h) < deg(f)`. The remainder
column `r` and the Bézout coefficient columns `s`, `t` are concrete data, the stored `len` is the
source's `λ`, and `bezout` records the source's identity `f * s i + h * t i = r i` (Theorem 17.4(i))
while `monic` records the source's monic normalization `r λ = lc(r λ) * gcd(f, h)`, i.e.
`f * s λ + h * t λ = C (f * s λ + h * t λ).leadingCoeff * gcd f h` (Theorem 17.4(i)). The two law
fields and the input hypothesis are `Prop`, so their proofs are the only deferred content. -/
structure PolynomialEEA (F : Type u) [Field F] where
  /-- The source's first input `f ∈ F[X]` to the extended Euclidean algorithm. -/
  f : F[X]
  /-- The source's second input `h ∈ F[X]`, with `deg(h) < deg(f)` (see `hdeg`). -/
  h : F[X]
  /-- The source's hypothesis `deg(h) < deg(f)` on the input to the extended Euclidean algorithm. -/
  hdeg : h.degree < f.degree
  /-- The remainder column `r i` of the table `EEA(f, h)`; the source's `r 0 = f` and `r 1 = h`. -/
  r : ℕ → F[X]
  /-- The Bézout coefficient column `s i` of the table `EEA(f, h)`; the source's `s 0 = 1`,
  `s 1 = 0`. -/
  s : ℕ → F[X]
  /-- The Bézout coefficient column `t i` of the table `EEA(f, h)`; the source's `t 0 = 0`,
  `t 1 = 1`. -/
  t : ℕ → F[X]
  /-- The source's `λ`: the last index for which the division step `r (i+1) = r (i-1) % r i` is
  performed, so that the table has indices `0, …, λ + 1`. -/
  len : ℕ
  /-- The Bézout identity `f * s i + h * t i = r i` of Theorem 17.4(i), valid at every index. -/
  bezout : ∀ i, f * s i + h * t i = r i
  /-- The source's initial remainder `r 0 = f` of the table `EEA(f, h)`. -/
  r_zero : r 0 = f
  /-- The source's second remainder `r 1 = h` of the table `EEA(f, h)`. -/
  r_one : r 1 = h
  /-- The monic normalization of Theorem 17.4(i): the last table entry satisfies
  `f * s λ + h * t λ = C (f * s λ + h * t λ).leadingCoeff * gcd f h`. -/
  monic : f * s len + h * t len = C (f * s len + h * t len).leadingCoeff * gcd f h
  /-- The columns come from one genuine extended Euclidean run. -/
  trace : ∃ q : ℕ → F[X], ANTLocal.Ch17.EuclideanTrace f h len r q ∧
    s = ANTLocal.Ch17.bezoutS q ∧ t = ANTLocal.Ch17.bezoutT q

/-- Structure floor for `PolynomialEEA`: build the source's table `EEA(f, h)` from the input
degree hypothesis, the three columns, the stored length `λ`, and the source's Bézout and initial
remainder laws. No instance declaration or registration mentions `PolynomialEEA`; it is passed as
an explicit parameter. -/
noncomputable def mkPolynomialEEA (F : Type u) [Field F] (f h : F[X]) (hdeg : h.degree < f.degree)
    (r s t : ℕ → F[X]) (len : ℕ)
    (bezout : ∀ i, f * s i + h * t i = r i) (r_zero : r 0 = f) (r_one : r 1 = h)
    (monic : f * s len + h * t len = C (f * s len + h * t len).leadingCoeff * gcd f h)
    (trace : ∃ q : ℕ → F[X], ANTLocal.Ch17.EuclideanTrace f h len r q ∧
      s = ANTLocal.Ch17.bezoutS q ∧ t = ANTLocal.Ch17.bezoutT q) :
    PolynomialEEA F where
  f := f
  h := h
  hdeg := hdeg
  r := r
  s := s
  t := t
  len := len
  bezout := bezout
  r_zero := r_zero
  r_one := r_one
  monic := monic
  trace := trace

/-- The source's selection rule for the by-product index of Theorem 17.8: `j` is the *smallest*
index (among `0, …, λ + 1`) such that `deg(r j) < r*`. This is the strict-degree sibling of the
integer Theorem 4.9's `RationalReconstruction.IsThreshold`; the minimality clause is part of the
source's statement, so it is kept rather than replaced by "some index". -/
def IsThreshold (F : Type u) [Field F] (R : PolynomialEEA F) (rStar : ℕ) (j : ℕ) : Prop :=
  (R.r j).degree < (rStar : WithBot ℕ) ∧ ∀ m, (R.r m).degree < (rStar : WithBot ℕ) → j ≤ m

/-- The defining clauses of `IsThreshold`: the degree bound `deg(r j) < r*` together with the
minimality of `j`. -/
theorem isThreshold_iff (F : Type u) [Field F] (R : PolynomialEEA F) (rStar : ℕ) (j : ℕ) :
    IsThreshold F R rStar j ↔
      (R.r j).degree < (rStar : WithBot ℕ) ∧
        ∀ m, (R.r m).degree < (rStar : WithBot ℕ) → j ≤ m :=
  Iff.rfl

/-- The degree bound clause of the threshold selection rule: the threshold index satisfies
`deg(r j) < r*`. -/
theorem isThreshold_degree_lt (F : Type u) [Field F] (R : PolynomialEEA F) {rStar : ℕ} {j : ℕ}
    (hj : IsThreshold F R rStar j) : (R.r j).degree < (rStar : WithBot ℕ) :=
  sorry

/-- The minimality clause of the threshold selection rule: no earlier index has `deg(r m) < r*`. -/
theorem isThreshold_minimal (F : Type u) [Field F] (R : PolynomialEEA F) {rStar : ℕ} {j : ℕ}
    (hj : IsThreshold F R rStar j) : ∀ m, (R.r m).degree < (rStar : WithBot ℕ) → j ≤ m :=
  sorry

/-- The source's by-products of `EEA(f, h)`: the values `(r', s', t')` read off the table at the
threshold index, `byProducts R j = (R.r j, R.s j, R.t j)`. This is concrete data, matching the
source's `r' := r j`, `s' := s j`, and `t' := t j`. -/
noncomputable def byProducts (F : Type u) [Field F] (R : PolynomialEEA F) (j : ℕ) :
    F[X] × F[X] × F[X] :=
  (R.r j, R.s j, R.t j)

/-- The defining projection of `byProducts`: the first component is `r' = r j`, the second is
`s' = s j`, and the third is `t' = t j`. -/
theorem byProducts_spec (F : Type u) [Field F] (R : PolynomialEEA F) (j : ℕ) :
    (byProducts F R j).1 = R.r j ∧ (byProducts F R j).2.1 = R.s j ∧
      (byProducts F R j).2.2 = R.t j :=
  sorry

/-- The Bézout identity at the threshold index: `f * s' + h * t' = r'`, the source's
`r j = f * s j + h * t j` of Theorem 17.4(i). -/
theorem bezout_byProducts (F : Type u) [Field F] (R : PolynomialEEA F) (j : ℕ) :
    R.f * (byProducts F R j).2.1 + R.h * (byProducts F R j).2.2 = (byProducts F R j).1 :=
  sorry

end PolynomialReconstruction

end
