/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_7_Assignment

/-!
# Definition 8.3.7: assignments and `k`-wise independence of random variables

The source-facing entries for Definition 8.3.7. The reusable owners live in the directly
importable module `Ch8.Definition_8_3_7_Assignment`:

* the assignment structure `ProbabilityTheory.Assignment` together with its event family
  `ProbabilityTheory.Assignment.event`;
* the assignment-quantified independence predicate `ProbabilityTheory.KWiseIndep`, its
  specification and monotonicity companions, and bridges to `kWiseIndep` and `iIndepFun`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u v w

open Assignment

/- Definition 8.3.7 (1): an assignment to a family of random variables `X : (i : ι) → Ω → S i`
is a family of values `s` with `s i` in the image of `X i` for each `i`; its associated family
of events is `i ↦ {ω | X i ω = s i}`. These are the bundled owner `ProbabilityTheory.Assignment`
(fields `value` and `mem_range`), its event family `Assignment.event`, the constructors
`Assignment.ofValue` / `Assignment.ofMem`, and the membership form
`mem_Assignment_event_iff`. -/
#check @ProbabilityTheory.Assignment
#check @ProbabilityTheory.Assignment.value
#check @ProbabilityTheory.Assignment.mem_range
#check @ProbabilityTheory.Assignment.event
#check @ProbabilityTheory.Assignment.ofValue
#check @ProbabilityTheory.Assignment.ofMem
#check @ProbabilityTheory.mem_Assignment_event_iff

/-- Existence characterization of assignments: a family of values `s` is the `value` of some
assignment to `X` exactly when each `s i` lies in the image of `X i`. -/
theorem Assignment.exists_value_eq_iff {Ω : Type u} {ι : Type v} {S : ι → Type w}
    (X : ∀ i, Ω → S i) (s : ∀ i, S i) :
    (∃ a : Assignment X, a.value = s) ↔ ∀ i, s i ∈ Set.range (X i) := sorry

/-- Definition 8.3.7 (2): for a family `{X i}` of random variables and a given positive
integer `k`, the family is `k`-wise independent with respect to `μ` if, for every assignment
`s : Assignment X` to `{X i}`, the family of events `{X i = s i}`, i.e. `s.event`, is `k`-wise
independent in the sense of `eventKWiseIndep`. The positivity of `k` is a reading restriction
of the source; the predicate is stated for `k : ℕ` so that downstream use can compare `k` with
`Nat.card ι`. -/
theorem kwiseIndep_iff_forall_assignment {Ω : Type u} {ι : Type v} {S : ι → Type w}
    [MeasurableSpace Ω] (X : ∀ i, Ω → S i) (k : ℕ) (μ : Measure Ω) :
    KWiseIndep X k μ ↔ ∀ s : Assignment X, eventKWiseIndep s.event k μ :=
  KWiseIndep.iff_forall_assignment

/-- Constructor form: the family `{X i}` is `k`-wise independent as soon as every assignment's
event family `{X i = s i}` is `k`-wise independent. -/
theorem kwiseIndep_of_forall_assignment {Ω : Type u} {ι : Type v} {S : ι → Type w}
    [MeasurableSpace Ω] {X : ∀ i, Ω → S i} {k : ℕ} {μ : Measure Ω}
    (h : ∀ s : Assignment X, eventKWiseIndep s.event k μ) : KWiseIndep X k μ :=
  KWiseIndep.of_forall_assignment h

/-- Event-level form: `k`-wise independence of `{X i}` gives `k`-wise independence of the event
family `{X i = s i}` for each assignment `s`. -/
theorem eventKWiseIndep_event {Ω : Type u} {ι : Type v} {S : ι → Type w}
    [MeasurableSpace Ω] {X : ∀ i, Ω → S i} {k : ℕ} {μ : Measure Ω}
    (h : KWiseIndep X k μ) (s : Assignment X) : eventKWiseIndep s.event k μ :=
  KWiseIndep.event_family h s

/- Companion API of the Definition 8.3.7 owners: monotonicity in `k` and the bridges to the
function-level projection predicate `kWiseIndep` and to mathlib's mutual independence
`iIndepFun`. -/
#check @ProbabilityTheory.KWiseIndep.mono
#check @ProbabilityTheory.KWiseIndep.mono_of_pos
#check @ProbabilityTheory.Assignment.of_kWiseIndep
#check @ProbabilityTheory.Assignment.iIndepFun

end ProbabilityTheory
