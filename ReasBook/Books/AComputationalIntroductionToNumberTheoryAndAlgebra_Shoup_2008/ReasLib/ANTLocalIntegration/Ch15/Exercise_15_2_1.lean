/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
/-! Random representations of one yield a discrete logarithm with
probability 1−1/q. The uniform marginal and representation relation are
explicit hypotheses about the actual generated pair law. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.RandomRepresentation
theorem logarithm_from_relation (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ)
    (r s : ZMod q) (hs : s≠0) (hrel : γ^r.val*α^s.val=1) :
    γ^((-r/s).val)=α := by sorry
theorem failure_probability (q : ℕ) [Fact q.Prime] (P : PMF (ZMod q × ZMod q))
    (hs : P.map Prod.snd=PMF.uniformOfFintype (ZMod q)) :
    (P.map Prod.snd) 0=(q:ℝ≥0∞)⁻¹ ∧
      (∑' t : ZMod q × ZMod q, if t.2≠0 then P t else 0)=1-(q:ℝ≥0∞)⁻¹ := by
  classical
  sorry
end ANTLocal.Ch15.RandomRepresentation
