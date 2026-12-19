/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.SampleLaw
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_3_2
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

open MeasureTheory ProbabilityTheory Filter
namespace Paper

noncomputable def normalizedLaw (kind : PairKind) (l m n : ℕ) (hn : 0 < n) :
    ProbabilityMeasure ℝ :=
  (sampleLaw m n hn).map (measurable_of_finite (normalized kind l m n)).aemeasurable

noncomputable def standardNormal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, by infer_instance⟩

noncomputable def cdf (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  (μ : Measure ℝ).real (Set.Iic x)

/-- Source theorem1.1, including its displayed Kolmogorov consequence and CLT.
The cutoff and constants depend only on l, uniformly in m,n in the stated range. -/
def MainTheoremStatement (kind : PairKind) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ N : ℕ, 0 < N ∧ ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
    (∀ m n : ℕ, 2 ≤ m → ∀ hn : 2 ≤ n, l ≤ n → N < n →
      ProbabilityMetric.wassersteinMetric (normalizedLaw kind l m n (by omega)) standardNormal
          ≤ B * (m : ℝ) ^ (-(1:ℝ)/2) ∧
      ∀ x : ℝ, |cdf (normalizedLaw kind l m n (by omega)) x - cdf standardNormal x|
          ≤ K * (m : ℝ) ^ (-(1:ℝ)/4)) ∧
    (∀ n : ℕ, ∀ hn : 2 ≤ n, l ≤ n → N < n → ∀ x : ℝ,
      Tendsto (fun m : ℕ ↦ cdf (normalizedLaw kind l m n (by omega)) x)
        atTop (nhds (cdf standardNormal x)))

/-- Theorem1.2 only displays the Wasserstein rate; the following prose is method commentary. -/
def UnitaryMainStatement : Prop :=
  ∀ l : ℕ, 0 < l → ∃ N : ℕ, 0 < N ∧ ∃ B : ℝ, 0 < B ∧
    ∀ m n : ℕ, 2 ≤ m → ∀ hn : 2 ≤ n, l ≤ n → N < n →
      ProbabilityMetric.wassersteinMetric
        (normalizedLaw .unitary l m n (by omega)) standardNormal
          ≤ B * (m : ℝ) ^ (-(1:ℝ)/2)

/-- Remark1.1.2 cites prior work; these claims have no proof in this PDF. -/
def PriorGcdLimitStatement : Prop :=
  (∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ x : ℝ,
    Tendsto (fun m : ℕ ↦ cdf (normalizedLaw .gcd 1 m n (by omega)) x)
      atTop (nhds (cdf standardNormal x))) ∧
  (∀ l : ℕ, 0 < l → ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ,
    ∀ n : ℕ, ∀ hn : 2 ≤ n, l ≤ n → N ≤ n →
      ProbabilityMetric.wassersteinMetric (normalizedLaw .gcd l n n (by omega)) standardNormal
        ≤ A * (n : ℝ)^(-(1:ℝ)/2))

/-- Joint independence from the entire outside family, not just pairwise independence. -/
def DependencyNeighborhoods {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (Y : Fin k → Ω → ℝ) (N : Fin k → Finset (Fin k)) : Prop :=
  ∀ i, i ∈ N i ∧
    IndepFun (Y i) (fun ω ↦ fun j : {j : Fin k // j ∉ N i} ↦ Y j ω) P

noncomputable def neighborhoodDegree {k : ℕ} (N : Fin k → Finset (Fin k)) : ℕ :=
  Finset.univ.sup (fun i ↦ (N i).card)

/-- Test-function form also works on the extended Wasserstein domain. -/
def WassersteinMeasureBound (μ ν : Measure ℝ) (b : ℝ) : Prop :=
  ∀ h : ℝ → ℝ, LipschitzWith 1 h →
    Integrable h μ ∧ Integrable h ν ∧ |(∫ x, h x ∂μ) - ∫ x, h x ∂ν| ≤ b

noncomputable def steinBound {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (Y : Fin k → Ω → ℝ) (N : Fin k → Finset (Fin k)) : ℝ :=
  let σ := Real.sqrt (ProbabilityTheory.variance (fun ω ↦ ∑ i, Y i ω) P)
  let D : ℝ := neighborhoodDegree N
  D^2 / σ^3 * (∑ i, ∫ ω, |Y i ω|^3 ∂P) +
    Real.sqrt 28 * D^((3:ℝ)/2) / (Real.sqrt Real.pi * σ^2) *
      Real.sqrt (∑ i, ∫ ω, (Y i ω)^4 ∂P)

/-- External Proposition4.2: no proof appears in this PDF.
`nondegenerate=false` retains the literal omitted sigma>0 hypothesis;
`true` is the nondegenerate version needed for a valid normalized-law application. -/
def SteinStatement (nondegenerate : Bool) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ) (Y : Fin k → Ω → ℝ) (N : Fin k → Finset (Fin k)),
    (∀ i, MemLp (Y i) 4 P) → (∀ i, ∫ ω, Y i ω ∂P = 0) →
    DependencyNeighborhoods P Y N →
    (nondegenerate = true → 0 < ProbabilityTheory.variance (fun ω ↦ ∑ i, Y i ω) P) →
    WassersteinMeasureBound
      (P.map (fun ω ↦ (∑ i, Y i ω) /
        Real.sqrt (ProbabilityTheory.variance (fun ω ↦ ∑ i, Y i ω) P)))
      (standardNormal : Measure ℝ) (steinBound P Y N)

/-- The PDF's 4m-7 exact count is kept separately from the main CLT statement.
Its neighborhood includes the index pair itself and its reversal. -/
def pairNeighborhood (m : ℕ) (i j : Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p ↦ p.1 ≠ p.2 ∧
    (p.1 = i ∨ p.1 = j ∨ p.2 = i ∨ p.2 = j))

def OriginalNeighborhoodCountStatement : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ i j : Fin m, i ≠ j →
    ((pairNeighborhood m i j).card : ℤ) = 4*(m:ℤ)-7

theorem pairNeighborhood_two :
    (pairNeighborhood 2 (0:Fin 2) (1:Fin 2)).card = 2 := by decide

theorem originalNeighborhoodCount_refuted : ¬ OriginalNeighborhoodCountStatement := by
  intro h
  have hh := h 2 (by decide) 0 1 (by decide)
  rw [pairNeighborhood_two] at hh
  norm_num at hh

end Paper
