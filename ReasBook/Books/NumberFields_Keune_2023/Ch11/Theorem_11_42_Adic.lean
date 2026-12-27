/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Bound
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Fields
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module
open scoped Pointwise TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime]
variable (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]

lemma mod_mem (n : ℕ) (x : M) :
    x ∈ (maximalIdeal ℤ_[p])^n • (⊤ : Submodule ℤ_[p] M) ↔
      ∃ y : M, (p:ℤ_[p])^n • y = x := by
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
  simp

set_option maxHeartbeats 1300000 in
lemma fg [IsHausdorff (maximalIdeal ℤ_[p]) M]
    [Finite (M ⧸ ((maximalIdeal ℤ_[p]) • (⊤ : Submodule ℤ_[p] M)))] : Module.Finite ℤ_[p] M := by
  classical
  let I := maximalIdeal ℤ_[p]
  let N := I • (⊤ : Submodule ℤ_[p] M)
  let Q := M ⧸ N
  letI := Fintype.ofFinite Q
  let f : (Q → ℤ_[p]) →ₗ[ℤ_[p]] M :=
    (Pi.basisFun ℤ_[p] Q).constr ℤ_[p] (fun i => (N.mkQ_surjective i).choose)
  haveI : IsAdicComplete I (Q → ℤ_[p]) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mp (NFLift.complete_map ℤ_[p] (Q → ℤ_[p]) I)
  apply Module.Finite.of_surjective f
  apply surjective_of_mkQ_comp_surjective (I := I)
  intro y
  refine ⟨Pi.basisFun ℤ_[p] Q y,?_⟩
  change N.mkQ (f _) = y
  simp only [f,Module.Basis.constr_basis]
  exact (N.mkQ_surjective y).choose_spec

set_option maxHeartbeats 1300000 in
lemma mod_card [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    Nat.card (M ⧸ ((maximalIdeal ℤ_[p]) • (⊤ : Submodule ℤ_[p] M))) =
      p ^ finrank ℤ_[p] M := by
  let I := maximalIdeal ℤ_[p]
  let k := ResidueField ℤ_[p]
  let e := PadicInt.residueField (p := p)
  haveI : Finite k := Finite.of_equiv _ e.symm.toEquiv
  haveI : Finite (k ⊗[ℤ_[p]] M) := Module.finite_of_finite k
  have hk : Nat.card k = p := by
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
  rw [← Nat.card_congr (TensorProduct.quotTensorEquivQuotSMul M I).toEquiv]
  change Nat.card (k ⊗[ℤ_[p]] M) = _
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite (k ⊗[ℤ_[p]] M)
  rw [Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := k),Module.finrank_baseChange,← Nat.card_eq_fintype_card,hk]

set_option maxHeartbeats 1300000 in
lemma finite_ring (A : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [IsDiscreteValuationRing A] [Algebra ℤ_[p] A] [CharP (ResidueField A) p]
    [Finite (ResidueField A)] [IsAdicComplete (maximalIdeal A) A] : Module.Finite ℤ_[p] A := by
  let I := maximalIdeal ℤ_[p]
  have hi : I.map (algebraMap ℤ_[p] A) = Ideal.span {(p:A)} := by
    rw [show I = _ from PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,map_natCast]
  haveI : IsHausdorff I A := IsHausdorff.of_map (J := maximalIdeal A)
    (by rw [hi,Ideal.span_singleton_le_iff_mem];exact p_mem A)
  haveI : Finite (A ⧸ (I • (⊤ : Submodule ℤ_[p] A))) := by
    rw [Ideal.smul_top_eq_map,hi]
    let J := Ideal.span {(p:A)}
    have hj : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
    obtain ⟨n,hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hj hπ
    have hr : J = maximalIdeal A ^ n := by
      rw [hn,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ,Ideal.span_singleton_pow]
    haveI : Finite (A ⧸ J) := by
      rw [hr]
      haveI : Finite (A ⧸ maximalIdeal A) := inferInstanceAs (Finite (ResidueField A))
      exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
    exact Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv ℤ_[p] J).symm.toEquiv
  exact fg A
end NFUnits
