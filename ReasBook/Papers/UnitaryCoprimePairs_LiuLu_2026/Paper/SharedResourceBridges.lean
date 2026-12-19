/-
Authors: Xuanzhi Ren, Yankun Wang
Released under Apache 2.0 license as described in the file LICENSE.
Local adaptation: Yankun Wang. The original sources are identified below.
-/

/-
Proof patterns: Xuanzhi Ren, optpku/ReasBook, released under Apache 2.0.
Adapted for this paper from ProbabilityTheory_Klenke_2020, Theorem_2_26
(disjoint coordinate blocks) and Example_17_55 (anchored Lipschitz bounds).
Source commit: 1a81b805876f7bae22add562878ca0d38ea47902.
Only the following narrow proofs are used; the external book is not imported.
-/
import UnitaryCoprimePairs_LiuLu_2026.Paper.Variance
import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceIntegration
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory
namespace Paper

/-- The concrete uniform sample measure is a product law. -/
theorem sampleLaw_eq_pi (m n : ℕ) (hn : 0 < n) :
    (sampleLaw m n hn : Measure (Sample m n)) =
      Measure.pi (fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n))) := by
  change uniformOn (Set.univ : Set (Fin m → Fin n)) = _
  simpa using (uniformOn_pi (f := fun _ : Fin m ↦ (Set.univ : Set (Fin n))))

/-- The actual shifted coordinate variables, not a second model, are jointly independent. -/
theorem iIndepFun_sample_values (m n : ℕ) (hn : 0 < n) :
    iIndepFun (fun i : Fin m ↦ fun x : Sample m n ↦ value x i)
      (sampleLaw m n hn : Measure (Sample m n)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [sampleLaw_eq_pi]
  exact iIndepFun_pi (fun _ ↦ (measurable_of_finite (fun z : Fin n ↦ z.val+1)).aemeasurable)

/-- Functions of disjoint coordinate pairs are independent; the gcd orientation is retained. -/
theorem indicators_independent_of_disjoint (kind : PairKind) (l m n : ℕ) (hn : 0 < n)
    (p q : Fin m × Fin m) (h : ¬ endpointOverlap p q) :
    IndepFun (fun x : Sample m n ↦ indicator kind l x p.1 p.2)
      (fun x : Sample m n ↦ indicator kind l x q.1 q.2)
      (sampleLaw m n hn : Measure (Sample m n)) := by
  have h00 : p.1 ≠ q.1 := fun e ↦ h (Or.inl e)
  have h01 : p.1 ≠ q.2 := fun e ↦ h (Or.inr (Or.inl e))
  have h10 : p.2 ≠ q.1 := fun e ↦ h (Or.inr (Or.inr (Or.inl e)))
  have h11 : p.2 ≠ q.2 := fun e ↦ h (Or.inr (Or.inr (Or.inr e)))
  have hind := (iIndepFun_sample_values m n hn).indepFun_prodMk_prodMk
    (fun i ↦ measurable_of_finite (fun x : Sample m n ↦ value x i))
    p.1 p.2 q.1 q.2 h00 h01 h10 h11
  let g : ℕ × ℕ → ℝ := fun z ↦ if pairGCD kind z.1 z.2 = l then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  simpa [Function.comp_def,g,indicator] using hind.comp hg hg

/-- Exact independence cancellation used in the paper's variance calculation. -/
theorem pairMoment_eq_product_of_disjoint (kind : PairKind) (l m n : ℕ) (hn : 0 < n)
    (p q : Fin m × Fin m) (h : ¬ endpointOverlap p q) :
    pairMoment kind l m n p q = pairMean kind l m n p * pairMean kind l m n q := by
  unfold pairMoment pairMean
  simp only [average_eq_integral_sampleLaw m n hn]
  exact (indicators_independent_of_disjoint kind l m n hn p q h).integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable
    (measurable_of_finite _).aestronglyMeasurable

/-- Specialization of the anchored test-function estimate from ReasBook Example17.55. -/
theorem anchoredLipschitz_abs_le {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : LipschitzWith 1 f)
    (x : ℝ) : |f x| ≤ |x| := by
  simpa [Real.dist_eq,h0] using hf.dist_le_mul x 0

/-- Finite first moments control all anchored Lipschitz tests. -/
theorem anchoredLipschitz_integrable (μ : Measure ℝ)
    (hμ : Integrable (fun x : ℝ ↦ |x|) μ) {f : ℝ → ℝ}
    (h0 : f 0 = 0) (hf : LipschitzWith 1 f) : Integrable f μ := by
  apply hμ.mono' hf.continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x ↦ by simpa [Real.norm_eq_abs] using anchoredLipschitz_abs_le h0 hf x)

end Paper
