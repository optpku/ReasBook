/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_LocalHom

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
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => AlgebraicClosure F
local notation "𝓘" => IntermediateField F (AlgebraicClosure F)
open scoped IsMulCommutative
variable [CharZero F] (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E]

set_option maxHeartbeats 2000000 in
lemma embedded_layer (K : 𝓘) [FiniteDimensional F K] [IsAbelianGalois F K]
    (i : K →ₐ[F] E) (a : Fˣ) (x : K) :
    i (onLayer K a x) = onLayer E a (i x) := by
  let j := E.val.comp i
  let g := Normal.algHomEquivAut F Ω K j
  have hg (z : K) : (g z : Ω) = (i z : Ω) :=
    DFunLike.congr_fun ((Normal.algHomEquivAut F Ω K).symm_apply_apply j) z
  have h : K ≤ E := by
    intro z hz
    obtain ⟨y,hy⟩ := g.surjective ⟨z,hz⟩
    have he : (i y : Ω) = z := (hg y).symm.trans (congrArg Subtype.val hy)
    exact he ▸ (i y).property
  let f := IntermediateField.inclusion h
  have hf (z : K) : f (g z) = i z := Subtype.ext (hg z)
  have he : g (onLayer K a x) = onLayer K a (g x) := by
    change (g * onLayer K a) x = (onLayer K a * g) x
    rw [mul_comm]
  rw [← hf, he, ← hf x]
  exact (congrArg (fun τ : Gal(K/F) => f (τ (g x))) (onLayer_restrict E K h a).symm).trans
    (restrictAlong_commutes f (onLayer E a) (g x))

end LocalField.NFArithmetic
