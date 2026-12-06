/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_2
@[expose] public section
namespace ANTLocal.Ch21
def D (p r k : ℕ) [Fact p.Prime] (hr : 0<r) (hk : Nat.Coprime k r) : Set (E p r) :=
  {α | σ p r k hr hk α=α^k}
theorem D_mul (p r k : ℕ) [Fact p.Prime] (hr : 0<r) (hk : Nat.Coprime k r)
    (α β : E p r) (hα : α∈D p r k hr hk) (hβ : β∈D p r k hr hk) :
    α*β∈D p r k hr hk := by
      change σ p r k hr hk α = α^k at hα
      change σ p r k hr hk β = β^k at hβ
      change σ p r k hr hk (α*β) = (α*β)^k
      rw [map_mul, hα, hβ, mul_pow]
end ANTLocal.Ch21
