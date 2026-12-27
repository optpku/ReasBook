/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Coordinates
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_EmbeddedLayer
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_FrobeniusTransport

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

attribute [local instance] copy_finite copy_abelian
variable [CharZero F]

set_option maxHeartbeats 2000000 in
lemma arithmetic_layer (E : 𝓘) [FiniteDimensional F E] [IsAbelianGalois F E] :
    arithmetic F E = onLayer E := by
  apply MonoidHom.ext
  intro a
  apply AlgEquiv.ext
  intro x
  apply (coordinate F E).injective
  exact (coordinates F E a x).trans
    (embedded_layer (asLayer F E) E (coordinate F E).toAlgHom a x).symm

variable (A B : Type v) [Field A] [Field B] [Algebra F A] [Algebra F B]
    [FiniteDimensional F A] [FiniteDimensional F B] [IsAbelianGalois F A] [IsAbelianGalois F B]

set_option maxHeartbeats 2000000 in
lemma arithmetic_restrict (i : A →ₐ[F] B) (a : Fˣ) :
    restrictAlong i (arithmetic F B a) = arithmetic F A a := by
  let j := (coordinate F B).toAlgHom.comp (i.comp (coordinate F A).symm.toAlgHom)
  have hj (x : A) : j (coordinate F A x) = coordinate F B (i x) := by
    change coordinate F B (i ((coordinate F A).symm (coordinate F A x))) = _
    rw [AlgEquiv.symm_apply_apply]
  apply AlgEquiv.ext
  intro x
  have he := embedded_layer (asLayer F B) (asLayer F A) j a (coordinate F A x)
  rw [← coordinates F A a x,hj,hj,← coordinates F B a (i x)] at he
  apply i.injective
  exact (restrictAlong_commutes i (arithmetic F B a) x).trans
    ((coordinate F B).injective he.symm)

set_option maxHeartbeats 2000000 in
lemma arithmetic_frobenius [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] (φ : Gal(A/F)) (hφ : IsFrobenius F A φ) (a : Fˣ) :
    arithmetic F A a = φ ^ valuation F a := by
  obtain ⟨v,t,loc,hv⟩ := NFArtin.extend F (asLayer F A)
  let e := AlgEquiv.autCongr (coordinate F A)
  have he : value (asLayer F A) a = e φ ^ valuation F a :=
    value_unramified _ (transport_frob (coordinate F A) φ hφ) a
  change e.symm (value (asLayer F A) a) = _
  rw [he,← map_zpow,e.symm_apply_apply]

end LocalField.NFArithmetic
