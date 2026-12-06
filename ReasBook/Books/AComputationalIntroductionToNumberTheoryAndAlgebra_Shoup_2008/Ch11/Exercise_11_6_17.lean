/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDDHRerandomization
public import Mathlib.Data.Nat.ModEq
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- The source quotient map is well-defined, is a homomorphism of the additive exponent group,
and has the two stated images. -/
theorem decisional_rerandomizer_hom_and_image {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α γT αT : (ZMod p)ˣ) (hγ : orderOf γ = q)
    (hα : α ∈ Subgroup.zpowers γ) (hγT : γT ∈ Subgroup.zpowers γ)
    (hαT : αT ∈ Subgroup.zpowers γ) :
    let H := Subgroup.zpowers (γ,α)
    let G := Subgroup.zpowers γ
    let ρ := sourceRhoHom q γ α γT αT (by sorry) (by sorry) (by sorry) (by sorry)
    (∀ r r' s s' : ℕ, Nat.ModEq q r r' → Nat.ModEq q s s' →
      (γ^r * γT^s, α^r * αT^s) = (γ^r' * γT^s', α^r' * αT^s')) ∧
    (∀ x y, ρ (x*y) = ρ x * ρ y) ∧
    ((γT,αT) ∈ H → Set.range ρ = (H : Set ((ZMod p)ˣ × (ZMod p)ˣ))) ∧
    ((γT,αT) ∉ H → Set.range ρ =
      (Subgroup.prod G G : Set ((ZMod p)ˣ × (ZMod p)ˣ))) := by sorry

end AntStatements.Ch11
