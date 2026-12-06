/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Probability.Distributions.Geometric
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- Exact halting words for one program/input are prefix-free; output is determined by the consumed word. -/
structure SourceWordProgram (X Y : Type*) where
  paths : X → Set (List Bool)
  output : X → List Bool → Y
  prefix_free : ∀ x u, u ∈ paths x → ∀ v, v ∈ paths x → u <+: v → u = v

def sourceWordWeight (w : List Bool) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(w.length : ℤ))

def sourceHaltingMass (P : Set (List Bool)) : ℝ≥0∞ :=
  ∑' w : P, sourceWordWeight w.val

def sourceExecLaw {X Y : Type*} (A : SourceWordProgram X Y) (x : X)
    (h : sourceHaltingMass (A.paths x) = 1) : PMF (A.paths x) :=
  ⟨fun w => sourceWordWeight w.val, by sorry⟩

def sourceExpectedRuntime {X Y : Type*} (A : SourceWordProgram X Y) (x : X) : ℝ≥0∞ :=
  ∑' w : A.paths x, (w.val.length : ℝ≥0∞) * sourceWordWeight w.val

def sourceSerialPaths {X Y Z : Type*} (A : SourceWordProgram X Y) (B : SourceWordProgram Y Z)
    (x : X) : Set (List Bool) :=
  {w | ∃ u ∈ A.paths x, ∃ v ∈ B.paths (A.output x u), w = u ++ v}

def sourceConditionalPaths {X Y : Type*} (A : SourceWordProgram X Bool)
    (B C : SourceWordProgram X Y) (x : X) : Set (List Bool) :=
  {w | ∃ u ∈ A.paths x, ∃ v ∈ (if A.output x u then B.paths x else C.paths x), w = u ++ v}

/-- Zero-based geometric failures, followed by one successful trial. -/
def sourceGeometric (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal ((1 - p) ^ n * p), by exact (by
    let P : unitInterval := ⟨p, hp.le, hp1⟩
    have hP : P ≠ 0 := by
      intro h
      exact hp.ne' (congrArg Subtype.val h)
    apply ENNReal.hasSum_coe.mpr
    rw [← Real.toNNReal_one]
    exact (hasSum_one_geometricMeasure hP).toNNReal (geometricMeasure_nonneg P))⟩

def sourceFairCoinTrials : PMF ℕ := sourceGeometric (1 / 2) (by norm_num) (by norm_num)

/-- Actual two-stage law: fair-coin first-hit count K, then first zero K-bit word hit count. -/
def sourceTwoLoopLaw : PMF (ℕ × ℕ) :=
  sourceFairCoinTrials.bind fun k =>
    (sourceGeometric (((2 : ℝ) ^ (k + 1))⁻¹) (by positivity) (by sorry)).map
      (fun j => (k + 1, j + 1))

end AntStatements.Ch9
