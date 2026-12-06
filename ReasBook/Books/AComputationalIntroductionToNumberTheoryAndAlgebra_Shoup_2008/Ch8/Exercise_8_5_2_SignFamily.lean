/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# Mutually independent uniform sign families

The source context behind Exercises about symmetric simple random walks: a family of real random
variables that are mutually independent and each uniformly distributed over `{-1, 1}`. The
predicate is recorded as a `Prop`-valued class over a fixed sample space, measure, and
`ℕ`-indexed step family, so that downstream items can state theorems in this context without
re-encoding the setup.
-/

open MeasureTheory ProbabilityTheory

universe u

@[expose] public section

namespace Ch8

/-- A family `Y : ℕ → Ω → ℝ` whose first `n` members are mutually independent under `μ`, each
uniformly distributed over `{-1, 1}`, each taking values in `{-1, 1}`, and each measurable. -/
class IsUniformSignIidFamily {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) : Prop where
  /-- The first `n` steps are mutually independent under `μ`. -/
  iIndepFun_steps : iIndepFun (fun i : Fin n ↦ Y i) μ
  /-- Every step among the first `n` has law `uniformOn {-1, 1}` under `μ`. -/
  hasLaw_steps : ∀ i : Fin n, HasLaw (Y i) (uniformOn ({-1, 1} : Set ℝ)) μ
  /-- Every step among the first `n` takes values in `{-1, 1}`. -/
  mem_steps : ∀ i : Fin n, ∀ ω, Y i ω ∈ ({-1, 1} : Set ℝ)
  /-- Every step among the first `n` is measurable, so that partial sums are measurable. -/
  measurable_steps : ∀ i : Fin n, Measurable (Y i)

/-- Characterization of `IsUniformSignIidFamily μ Y n` by its four defining properties. -/
theorem isUniformSignIidFamily_iff {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) :
    IsUniformSignIidFamily μ Y n ↔
      iIndepFun (fun i : Fin n ↦ Y i) μ ∧
        (∀ i : Fin n, HasLaw (Y i) (uniformOn ({-1, 1} : Set ℝ)) μ) ∧
        (∀ i : Fin n, ∀ ω, Y i ω ∈ ({-1, 1} : Set ℝ)) ∧
        (∀ i : Fin n, Measurable (Y i)) := sorry

/-- A family satisfying `IsUniformSignIidFamily μ Y n` is mutually independent. -/
theorem IsUniformSignIidFamily.indep {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : IsUniformSignIidFamily μ Y n) :
    iIndepFun (fun i : Fin n ↦ Y i) μ := hY.iIndepFun_steps

/-- Every step of a family satisfying `IsUniformSignIidFamily μ Y n` is uniformly distributed over
`{-1, 1}`. -/
theorem IsUniformSignIidFamily.hasLaw {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : IsUniformSignIidFamily μ Y n) (i : Fin n) :
    HasLaw (Y i) (uniformOn ({-1, 1} : Set ℝ)) μ := hY.hasLaw_steps i

/-- Every value of a family satisfying `IsUniformSignIidFamily μ Y n` lies in `{-1, 1}`. -/
theorem IsUniformSignIidFamily.mem {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : IsUniformSignIidFamily μ Y n) (i : Fin n) (ω : Ω) :
    Y i ω ∈ ({-1, 1} : Set ℝ) := hY.mem_steps i ω

/-- Every step of a family satisfying `IsUniformSignIidFamily μ Y n` is measurable. -/
theorem IsUniformSignIidFamily.measurable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : IsUniformSignIidFamily μ Y n) (i : Fin n) :
    Measurable (Y i) := hY.measurable_steps i

/-- The full source context exposed at once: independence, uniform marginal laws, the `{-1, 1}`
range, and measurability of the first `n` steps. -/
theorem IsUniformSignIidFamily.spec {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : IsUniformSignIidFamily μ Y n) :
    iIndepFun (fun i : Fin n ↦ Y i) μ ∧
      (∀ i : Fin n, HasLaw (Y i) (uniformOn ({-1, 1} : Set ℝ)) μ) ∧
      (∀ i : Fin n, ∀ ω, Y i ω ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ i : Fin n, Measurable (Y i)) :=
  (isUniformSignIidFamily_iff μ Y n).mp hY

end Ch8

end
