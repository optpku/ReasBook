/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_5_ShiftedValue

/-!
# Exercise 15.3.5 (foundation): the Stage-1 sampling datum with a shared `δ`

Shoup, §15.3 *An algorithm for factoring integers*. The Stage-1 samples are a single shift
`δ ∈ Zₙ*`, the first sample `α₁ ∈ Zₙ*` drawn together with `δ`, and further samples `αᵢ ∈ Zₙ*`,
`i > 1`, drawn while `δ` is held fixed. The tested values are `rep(α₁² δ)` and `rep(αᵢ² δ)`.
-/

public section

namespace Ch15

/-- Finite Stage-1 sampling data of Exercise 15.3.5: the shared shift `δ`, the first sample `α₁`,
and the further samples `αᵢ` for `i > 1`. -/
structure ShiftedSample (n : ℕ) [NeZero n] (k : ℕ) where
  /-- The shift `δ ∈ Zₙ*`, the same value in every relation. -/
  δ : (ZMod n)ˣ
  /-- The first sample `α₁ ∈ Zₙ*`, drawn together with `δ`. -/
  alphaFirst : (ZMod n)ˣ
  /-- The samples `αᵢ ∈ Zₙ*`, `i > 1`, drawn with `δ` fixed. -/
  alphaLater : Fin k → (ZMod n)ˣ

/-- Constructor for Stage-1 sampling data from explicit sampled units in `Zₙ*`. -/
def ShiftedSample.mk' (n : ℕ) [NeZero n] (k : ℕ) (δ alphaFirst : (ZMod n)ˣ)
    (alphaLater : Fin k → (ZMod n)ˣ) : ShiftedSample n k :=
  { δ := δ, alphaFirst := alphaFirst, alphaLater := alphaLater }

/-- The first relation's tested value `rep(α₁² δ)`. -/
def ShiftedSample.firstValue {n k : ℕ} [NeZero n] (S : ShiftedSample n k) : ℕ :=
  shiftedSearchValue S.alphaFirst S.δ

/-- Rewrite companion for the first relation's tested value `rep(α₁² δ)`. -/
theorem ShiftedSample.firstValue_def {n k : ℕ} [NeZero n] (S : ShiftedSample n k) :
    S.firstValue = ((S.alphaFirst : ZMod n) ^ 2 * (S.δ : ZMod n)).val := sorry

/-- A later relation's tested value `rep(αᵢ² δ)`, with the shared `δ`. -/
def ShiftedSample.laterValue {n k : ℕ} [NeZero n] (S : ShiftedSample n k) (i : Fin k) : ℕ :=
  shiftedSearchValue (S.alphaLater i) S.δ

/-- Rewrite companion for a later relation's tested value `rep(αᵢ² δ)`. -/
theorem ShiftedSample.laterValue_def {n k : ℕ} [NeZero n] (S : ShiftedSample n k) (i : Fin k) :
    S.laterValue i = ((S.alphaLater i : ZMod n) ^ 2 * (S.δ : ZMod n)).val := sorry

/-- The first relation's attempt stops when `rep(α₁² δ)` is `y`-smooth. -/
def ShiftedSample.firstStops {n k : ℕ} [NeZero n] (S : ShiftedSample n k) (y : ℕ) : Prop :=
  shiftedSmooth y S.alphaFirst S.δ

/-- Membership companion for the first stop condition: `rep(α₁² δ) has all prime factors at most y`. -/
theorem ShiftedSample.first_stops_iff {n k : ℕ} [NeZero n] (S : ShiftedSample n k) (y : ℕ) :
    S.firstStops y ↔ AntStatements.Ch15.sourceSEFSmooth y ((S.alphaFirst : ZMod n) ^ 2 * (S.δ : ZMod n)).val :=
  sorry

/-- A later relation's attempt stops when `rep(αᵢ² δ)` is `y`-smooth. -/
def ShiftedSample.laterStops {n k : ℕ} [NeZero n] (S : ShiftedSample n k) (y : ℕ)
    (i : Fin k) : Prop :=
  shiftedSmooth y (S.alphaLater i) S.δ

/-- Membership companion for a later stop condition: `rep(αᵢ² δ) has all prime factors at most y`. -/
theorem ShiftedSample.later_stops_iff {n k : ℕ} [NeZero n] (S : ShiftedSample n k) (y : ℕ)
    (i : Fin k) :
    S.laterStops y i ↔ AntStatements.Ch15.sourceSEFSmooth y ((S.alphaLater i : ZMod n) ^ 2 * (S.δ : ZMod n)).val := sorry

end Ch15

end
