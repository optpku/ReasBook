/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFMultipleRoots
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Lemma_15_3_2
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable

/-- Part(a): all ell dependencies can be computed by one genuine finite Gaussian-elimination program. -/
theorem sef_multiple_dependencies_actual_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ k ell : ℕ, 0 < ell → ∀ rows : Fin (k+1+ell) → Fin (k+1) → ℤ,
      let input := [(k : ℤ),(ell : ℤ)] ++ (List.ofFn (fun i => List.ofFn (rows i))).flatten
      ∃ c : Fin ell → Fin (k+1+ell) → Bool,
        LinearIndependent (ZMod 2) (fun j i => if c j i then (1 : ZMod 2) else 0) ∧
        (∀ j v, Even (∑ i, if c j i then rows i v else 0)) ∧
        ANTLocal.IntRAM.ComputesWithin program input
          ((List.ofFn (fun j => List.ofFn (c j))).flatten.map (fun b => if b then 1 else 0))
          (K * ((ANTLocal.IntRAM.serialize input).length+1)^e) C d := by sorry

/-- Part(b): one biased-delta experiment, not ell independent repetitions of stage one.
The selector sees only exponent rows and hence cannot depend on the hidden root signs. -/
theorem sef_multiple_roots_joint_law (n y ell : ℕ) [NeZero n]
    (hvalid : SourceSEFValid n y) (hell : 0 < ell)
    (select : (Fin ((sourceSEFFactorBase y).card+1+ell) →
      Fin ((sourceSEFFactorBase y).card+1) → ℤ) →
      Fin ell → Fin ((sourceSEFFactorBase y).card+1+ell) → Bool)
    (hind : ∀ rows, LinearIndependent (ZMod 2)
      (fun j i => if select rows j i then (1 : ZMod 2) else 0))
    (heven : ∀ rows j v, Even (∑ i, if select rows j i then rows i v else 0)) :
    let law := sourceSEFRelationsLaw ((sourceSEFFactorBase y).card+1+ell)
      (sourceSEFSmoothUnits n y) (by sorry)
    let gamma := sourceSEFMultiGamma n y ell hvalid select
    law.map gamma = sourceSEFProductLaw ell
      (fun _ => PMF.uniformOfFinset (sourceSEFRootSet n) (by sorry)) ∧
    iIndepFun (fun j o => gamma o j) law.toMeasure ∧
    (∀ j, (law.map (fun o => gamma o j)) = PMF.uniformOfFinset (sourceSEFRootSet n) (by sorry)) ∧
    1 - (1/2 : ℝ)^ell ≤ law.toMeasure.real
      {o | ∃ j, 1 < Nat.gcd (((gamma o j : ZMod n)-1).val) n ∧
        Nat.gcd (((gamma o j : ZMod n)-1).val) n < n} := by sorry

/-- The whole amplified procedure has actual expected time for k+1+ell relations and one dependence basis. -/
theorem sef_amplified_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (n y ell : ℕ) [NeZero n] (hvalid : SourceSEFValid n y), 0 < ell →
      let k := (sourceSEFFactorBase y).card
      let σ := sourceSEFFraction (sourceSEFSmoothUnits n y)
      ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ),(y : ℤ),(ell : ℤ)] (sourceSEFValidOutput n)
        (ENNReal.ofReal (K * (σ⁻¹*k*(k+1+ell)+(k+ell+1)^3) * (n.size+1)^e)) C d ∧
      ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
        [(n : ℤ),(y : ℤ),(ell : ℤ)] (fun out => out = [-1]) =
          (2 / (2 : ℝ≥0∞)^n.primeFactors.card)^ell ∧
      ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
        [(n : ℤ),(y : ℤ),(ell : ℤ)] (fun out => out = [-1]) ≤ (1/2 : ℝ≥0∞)^ell := by sorry

theorem sef_twenty_relations_million_bound : (1/2 : ℝ)^20 < 1/1000000 := by norm_num

/-! Source discrepancy: printed PDFp413 (physical431), the Job and Markdown write2Z^(k+2)
in part(a). Each v_i has k+1 coordinates and part(b) has e_1,...,e_{k+1}; the well-typed parity
sum above therefore has k+1 coordinates. Source files are preserved unchanged. The source's
“hardly noticeable” running-time assessment for ell=20 is qualitative, not a new numerical cost claim. -/
end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF pp. 431–432.































-/
