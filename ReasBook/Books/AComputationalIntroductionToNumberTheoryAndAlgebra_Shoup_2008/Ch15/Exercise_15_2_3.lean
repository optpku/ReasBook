/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
/-! Independent r,s,δ̂ trials; the q-th-power shift is essential for the
uniform law on all nonzero residues. The legacy helper's assertion that
unit representatives are bijective onto a set containing zero is not used. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLSampling
open ANTLocal.SmoothRelations
attribute [local instance] Classical.propDecidable
theorem uniform_candidate (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq : q∣p-1) (hq₂ : ¬ q^2∣p-1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ) :
    (trialLaw p q).map (candidate γ α)=PMF.uniformOfFintype (ZMod p)ˣ := by sorry
theorem representative_probability (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq : q∣p-1) (hq₂ : ¬ q^2∣p-1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ)
    (a : ℕ) (ha : 1≤a) (hap : a<p) :
    ((trialLaw p q).map (fun t => (candidate γ α t).val.val)) a=(p-1:ℝ≥0∞)⁻¹ := by sorry
theorem lucky_trial_factorization (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (y : ℕ) (t : Trial p q)
    (hlucky : Smooth y (candidate γ α t).val.val) :
    (candidate γ α t).val.val=
      ∏ l ∈ primeBase y, l^((candidate γ α t).val.val.factorization l) ∧
    ((candidate γ α t):ZMod p) =
      ∏ l ∈ primeBase y, (l:ZMod p)^((candidate γ α t).val.val.factorization l) := by sorry

/-- Fresh independent retries condition the uniform exponent-and-shift trial on
successful trial division, preserving the actual accepted factorization law. -/
theorem accepted_trial_conditioning {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (y : ℕ) (t : Trial p q) :
    let A := fun u : Trial p q => Smooth y (candidate γ α u).val.val
    acceptedTrial γ α y t =
      if A t then trialLaw p q t / (∑' u : Trial p q, if A u then trialLaw p q u else 0)
      else 0 := by sorry

end ANTLocal.Ch15.SEDLSampling
