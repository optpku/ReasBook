/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Model
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory
namespace Paper

/-- Canonical finite product sample. Nonemptiness is explicit; n=0 is excluded. -/
noncomputable def sampleLaw (m n : ℕ) (hn : 0 < n) : ProbabilityMeasure (Sample m n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨uniformOn Set.univ,
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩

/-- Pending integration bridge: finite averages equal the usual probability integrals.
The finite definitions are concrete; this bridge is not silently assumed. -/
def FiniteMeasureBridgeStatement : Prop :=
  ∀ m n : ℕ, ∀ hn : 0 < n, ∀ f : Sample m n → ℝ,
    average f = ∫ x, f x ∂(sampleLaw m n hn : Measure (Sample m n))

end Paper
