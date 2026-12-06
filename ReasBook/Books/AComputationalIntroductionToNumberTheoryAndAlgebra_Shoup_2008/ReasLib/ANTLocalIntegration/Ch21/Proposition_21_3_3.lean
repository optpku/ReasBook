/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_2
public import Mathlib.Data.ZMod.Units
/-! Faithful cyclic-coordinate action of (Z/rZ)ˣ and its abelian image. -/
@[expose] public section
namespace ANTLocal.Ch21
theorem sigma_equal_iff (p r k k' : ℕ) [Fact p.Prime] (hr : 0<r)
    (hk : Nat.Coprime k r) (hk' : Nat.Coprime k' r) :
    (σ p r k hr hk=σ p r k' hr hk' ↔ (ξ p r)^k=(ξ p r)^k') ∧
      ((ξ p r)^k=(ξ p r)^k' ↔ k ≡ k' [MOD r]) := by sorry
theorem sigma_composition (p r k k' : ℕ) [Fact p.Prime] (hr : 0<r)
    (hk : Nat.Coprime k r) (hk' : Nat.Coprime k' r) :
    (σ p r k hr hk).trans (σ p r k' hr hk') =
      σ p r (k*k') hr (by sorry) ∧
    (σ p r k' hr hk').trans (σ p r k hr hk) =
      σ p r (k*k') hr (by sorry) := by sorry
theorem sigma_group (p r : ℕ) [Fact p.Prime] (hr : 0<r) :
    ∃ H : Subgroup (E p r ≃ₐ[ZMod p] E p r), ∃ e : (ZMod r)ˣ ≃* H,
      (∀ k : ℕ, ∀ hk : Nat.Coprime k r,
        (e (ZMod.unitOfCoprime k hk)).val=σ p r k hr hk) ∧
      (∀ a b : H, a*b=b*a) := by sorry
end ANTLocal.Ch21
