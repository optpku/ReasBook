/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- The source representations are residues with their unique representatives0,...,q-1. -/
def sourceRepresentation {p q : ℕ} [NeZero p] [NeZero q]
    (γ α δ : (ZMod p)ˣ) (rs : ZMod q × ZMod q) : Prop := γ ^ rs.1.val * α ^ rs.2.val = δ

/-- Parts(a)-(c): exact counts, the unique zero-second-coordinate representation, and the two explicit reductions. -/
theorem discrete_log_representations {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ) :
    (∀ δ : (ZMod p)ˣ, δ ∈ Subgroup.zpowers γ →
      ((Finset.univ : Finset (ZMod q × ZMod q)).filter (sourceRepresentation γ α δ)).card = q ∧
      ∃! rs : ZMod q × ZMod q, sourceRepresentation γ α δ rs ∧ rs.2 = 0) ∧
    (∀ rs : ZMod q × ZMod q, sourceRepresentation γ α 1 rs → rs.2 ≠ 0 →
      γ ^ ((-rs.1 / rs.2).val) = α) ∧
    (∀ (δ : (ZMod p)ˣ) (rs rt : ZMod q × ZMod q),
      sourceRepresentation γ α δ rs → sourceRepresentation γ α δ rt → rs ≠ rt →
      rs.2 ≠ rt.2 ∧ γ ^ (((rt.1 - rs.1) / (rs.2 - rt.2)).val) = α) := by sorry

/-- Source oracle responses are binary-serialized representations; all other oracle keys return nothing. -/
def sourceRepresentationOracle {p q : ℕ} [NeZero p] [NeZero q]
    (γ : (ZMod p)ˣ) (oracle : (ZMod p)ˣ → ZMod q × ZMod q) : ANTLocal.RandomIntRAM.Oracles :=
  fun key request => if key = 0 then
    if h : ∃ δ : (ZMod p)ˣ, request = ANTLocal.IntRAM.serialize [((δ : ZMod p).val : ℤ)] ∧
        δ ∈ Subgroup.zpowers γ then
      let rs := oracle (Classical.choose h)
      ANTLocal.IntRAM.serialize [(rs.1.val : ℤ),(rs.2.val : ℤ)]
    else [] else []

/-- A single random known representation differs in its second coordinate from the oracle's with probability1-1/q. -/
theorem representation_oracle_one_query_success {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (oracle : (ZMod p)ˣ → ZMod q × ZMod q)
    (hOracle : ∀ δ, δ ∈ Subgroup.zpowers γ → sourceRepresentation γ α δ (oracle δ)) :
    (PMF.uniformOfFintype (ZMod q × ZMod q)).toMeasure.real
      {rs | rs.2 ≠ (oracle (γ ^ rs.1.val * α ^ rs.2.val)).2} = 1 - 1 / q := by sorry

/-- Parts(b),(c) are efficient actual computations of the displayed modular quotients. -/
theorem representation_quotients_actual_programs :
    ∃ B C : ANTLocal.IntRAM.Program, ∃ A d K e : ℕ, 0 < A ∧ 0 < K ∧
      ∀ (q r s r' s' : ℕ), q.Prime → r < q → s < q → r' < q → s' < q →
      (s ≠ 0 → ANTLocal.IntRAM.ComputesWithin B [(q : ℤ),(r : ℤ),(s : ℤ)]
        [(Int.emod (-(r : ℤ) * Int.gcdA s q) q)] (K * (q.size + 1)^e) A d) ∧
      (s ≠ s' → ANTLocal.IntRAM.ComputesWithin C
        [(q : ℤ),(r : ℤ),(s : ℤ),(r' : ℤ),(s' : ℤ)]
        [(Int.emod (((r' : ℤ)-r) * Int.gcdA ((s : ℤ)-s') q) q)]
        (K * (q.size + 1)^e) A d) := by sorry

/-- Part(d) is an actual oracle reduction. The expected bound charges query/response lengths, not oracle internal work. -/
theorem representation_oracle_actual_reduction :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ),
      orderOf γ = q → α ∈ Subgroup.zpowers γ →
      ∀ oracle : (ZMod p)ˣ → ZMod q × ZMod q,
      (∀ δ, δ ∈ Subgroup.zpowers γ → sourceRepresentation γ α δ (oracle δ)) →
      ANTLocal.RandomIntRAM.ExpectedOracleWithin program (sourceRepresentationOracle γ oracle)
        [(p : ℤ),(q : ℤ),((γ : ZMod p).val : ℤ),((α : ZMod p).val : ℤ)]
        (fun out => ∃ x : ℕ, x < q ∧ γ^x = α ∧ out = [(x : ℤ)])
        (K * (p.size + 1)^e : ℝ≥0∞) C d := by sorry
end AntStatements.Ch11
