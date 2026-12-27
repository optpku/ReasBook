/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Inertia
public import NumberFields_Keune_2023.Ch7.Theorem_7_122
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormTower
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

open Restriction
open scoped Pointwise

lemma finite_quotients (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Ring.HasFiniteQuotients O[K] := by
  letI := field_dvr K
  letI : Finite (O[K] ⧸ P[K]) := inferInstanceAs (Finite (ResidueField (v₀ K).integer))
  constructor
  intro I hI
  obtain ⟨n,rfl⟩ := nonzero_power hI
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

set_option maxHeartbeats 1500000 in
lemma local_solvable : IsSolvable Gal(E/F) := by
  let D := O[E].decompositionSubgroup F
  let e : D ≃* Gal(E/F) := MulEquiv.ofBijective D.subtype
    ⟨Subtype.val_injective,fun g => ⟨lift F E g,rfl⟩⟩
  letI : IsGaloisGroup D F E := IsGaloisGroup.of_mulEquiv e (fun _ _ => rfl)
  letI := field_dvr F
  letI := field_dvr E
  letI := integral_torsionFree F E
  letI := NumberField.LocalField.moduleFinite_canonical_integer (F:=F) (E:=E)
  letI : SMulDistribClass D O[E] E :=
    ⟨by intro g x y; exact (g : Gal(E/F)).map_mul (x:E) y⟩
  letI : IsGaloisGroup D O[F] O[E] := IsGaloisGroup.of_isFractionRing D O[F] O[E] F E
  letI : Finite (O[F] ⧸ P[F]) := inferInstanceAs (Finite (ResidueField (v₀ F).integer))

  letI := finite_quotients F
  let p := ringChar (O[F] ⧸ P[F])
  have hs := (NumberFieldText.Ch7.wildInertia_p_group_sylow_and_decomposition_solvable
    (G:=D) P[F] (IsDiscreteValuationRing.not_a_field O[F]) P[E] p).2.2
  have he : MulAction.stabilizer D P[E] = ⊤ := by
    refine top_unique fun σ _ => ?_
    rw [MulAction.mem_stabilizer_iff, Ideal.pointwise_smul_eq_comap]
    exact IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _
      (MulSemiringAction.toRingAut D O[E] σ).symm.surjective)
  rw [he] at hs
  letI := hs
  apply solvable_of_surjective (f:=e.toMonoidHom.comp (⊤ : Subgroup D).subtype)
  exact e.surjective.comp (Subgroup.topEquiv (G:=D)).surjective

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma normal_step {G : Type u} [Group G] [Finite G] [IsSolvable G]
    (h : 1 < Nat.card G) (hp : ¬ (Nat.card G).Prime) :
    ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
  by_contra! hn
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp h
  letI : IsSimpleGroup G := ⟨fun H ht => or_iff_not_imp_left.mpr (hn H ht)⟩
  letI : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
  exact hp (Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup G))

end NumberField.Ramification.NormTower
