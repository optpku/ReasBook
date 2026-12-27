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
variable (F : Type u) [Field F] (A : Type v) [Field A] [Algebra F A] [FiniteDimensional F A]

def asLayer : IntermediateField F (AlgebraicClosure F) :=
  (IsAlgClosed.lift : A →ₐ[F] AlgebraicClosure F).fieldRange

def coordinate : A ≃ₐ[F] asLayer F A :=
  (IsAlgClosed.lift : A →ₐ[F] AlgebraicClosure F).equivFieldRange

lemma copy_finite : FiniteDimensional F (asLayer F A) :=
  Module.Finite.of_surjective (coordinate F A).toLinearMap (coordinate F A).surjective

lemma copy_abelian [IsAbelianGalois F A] : IsAbelianGalois F (asLayer F A) :=
  .of_algHom (coordinate F A).symm.toAlgHom

attribute [local instance] copy_finite copy_abelian

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [IsAbelianGalois F A]

/-- The concrete family, transported back from the fixed closure. -/
def arithmetic : Fˣ →* Gal(A/F) :=
  (AlgEquiv.autCongr (coordinate F A).symm).toMonoidHom.comp (onLayer (asLayer F A))

lemma coordinates (a : Fˣ) (x : A) :
    coordinate F A (arithmetic F A a x) = onLayer (asLayer F A) a (coordinate F A x) :=
  (coordinate F A).apply_symm_apply _

lemma arithmetic_surjective : Function.Surjective (arithmetic F A) :=
  (AlgEquiv.autCongr (coordinate F A).symm).surjective.comp (onLayer_surjective (asLayer F A))

set_option maxHeartbeats 2000000 in
lemma arithmetic_ker : (arithmetic F A).ker = Algebra.normGroup F A := by
  let i := (IsAlgClosed.lift : A →ₐ[F] AlgebraicClosure F)
  let e := AlgEquiv.autCongr (coordinate F A).symm
  have hn : Algebra.normGroup F (asLayer F A) = Algebra.normGroup F A :=
    NFNormOrder.norm_image i
  rw [← hn,← onLayer_ker]
  apply Subgroup.ext
  intro a
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  change e (onLayer (asLayer F A) a) = 1 ↔ _
  rw [← map_one e,e.injective.eq_iff]

end LocalField.NFArithmetic
