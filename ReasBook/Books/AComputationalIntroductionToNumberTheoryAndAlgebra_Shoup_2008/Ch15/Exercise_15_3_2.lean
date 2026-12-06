/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable

/-- The source CRT description, exact square-root count and the factor produced by a mixed sign pattern. -/
theorem sef_square_roots_crt_and_gcd (n w : ℕ) [NeZero n] (hw : 2 ≤ w)
    (q f : Fin w → ℕ) (hq : ∀ i, (q i).Prime ∧ Odd (q i))
    (hinj : Function.Injective q) (hf : ∀ i, 0 < f i)
    (hn : n = ∏ i, q i ^ f i) :
    ∃ θ : ZMod n ≃+* ((i : Fin w) → ZMod (q i ^ f i)),
      (∀ a : ZMod n, ∀ i, θ a i = (a.val : ZMod (q i ^ f i))) ∧
      (∀ γ : (ZMod n)ˣ,
        γ ∈ sourceSEFRootSet n ↔ ∀ i, θ (γ : ZMod n) i = 1 ∨ θ (γ : ZMod n) i = -1) ∧
      (sourceSEFRootSet n).card = 2 ^ w ∧
      (∀ γ : (ZMod n)ˣ, γ ∈ sourceSEFRootSet n →
        Nat.gcd (((γ : ZMod n)-1).val) n =
          ∏ i ∈ Finset.univ.filter (fun i => θ (γ : ZMod n) i = 1), q i ^ f i) ∧
      (∀ γ : (ZMod n)ˣ, γ ∈ sourceSEFRootSet n → γ ≠ 1 → γ ≠ -1 →
        1 < Nat.gcd (((γ : ZMod n)-1).val) n ∧ Nat.gcd (((γ : ZMod n)-1).val) n < n) := by sorry

/-- The failure mass consists of exactly the two constant sign patterns. -/
theorem sef_random_square_root_splits (n w : ℕ) [NeZero n] (hw : 2 ≤ w)
    (q f : Fin w → ℕ) (hq : ∀ i, (q i).Prime ∧ Odd (q i))
    (hinj : Function.Injective q) (hf : ∀ i, 0 < f i) (hn : n = ∏ i, q i ^ f i) :
    let μ := (PMF.uniformOfFinset (sourceSEFRootSet n) (by sorry)).toMeasure
    μ.real {γ | γ ≠ 1 ∧ γ ≠ -1} = 1 - 2 / (2 : ℝ)^w ∧
    1 / 2 ≤ μ.real {γ | 1 < Nat.gcd (((γ : ZMod n)-1).val) n ∧
      Nat.gcd (((γ : ZMod n)-1).val) n < n} := by sorry

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.













-/
