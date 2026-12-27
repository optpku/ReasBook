/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_DescendAction

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArithmetic
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open NFArtin
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (ValuativeRel.valuation K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (ValuativeRel.valuation K)
local notation "q[" K "]" => Nat.card κ[K]
local notation "𝓝[" K "," L "]" => Units.map (Algebra.norm K : L →* K)
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]
variable {L : Type w} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [FiniteDimensional F L]
    [Algebra E L] [FiniteDimensional E L] [IsScalarTower F E L]
    [(v₀ F).HasExtension (v₀ L)] [(v₀ E).HasExtension (v₀ L)]

set_option maxHeartbeats 2000000 in
lemma compare_action [Normal F E] {A B : Type*} [Field A] [Field B] [Algebra B A]
    (i : A → E) (hi : Function.Injective i) (σ τ : Gal(A/B)) (φ : Gal(E/F))
    (hφ : IsFrobenius F E φ) (δ : Gal(L/F)) (hc : ∀ x, i (σ x) = φ (i x))
    (hd : ∀ x, algebraMap E L (i (τ x)) = δ (algebraMap E L (i x)))
    {k : ℕ} (hk : ∀ y : κ[L], reduceHom δ y = y ^ (q[F] ^ k)) :
    τ = σ ^ k := by
  have he : δ.restrictNormal E = φ ^ k :=
    frobenius_power hφ k (descend_power (δ.restrictNormal_commutes E) hk)
  have hp (n : ℕ) (x : A) : i ((σ ^ n) x) = (φ ^ n) (i x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change i (σ ((σ ^ n) x)) = φ ((φ ^ n) (i x))
      rw [hc,ih]
  apply AlgEquiv.ext
  intro x
  apply hi
  rw [hp,← he]
  apply (algebraMap E L).injective
  exact (hd x).trans (δ.restrictNormal_commutes E (i x)).symm

end LocalField.NFArithmetic
