/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public noncomputable section
open IsLocalRing Polynomial
namespace NFLift
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000 in
lemma complete_map (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [StrongRankCondition A] [Module.Free A B] [Module.Finite A B] (I : Ideal A) [IsAdicComplete I A] :
    IsAdicComplete (I.map (algebraMap A B)) B := by
  rw [IsAdicComplete.map_algebraMap_iff, ← AdicCompletion.of_bijective_iff]
  classical
  let b := (Module.finBasis A B).equivFun
  let e := (AdicCompletion.congr I b).trans (AdicCompletion.piEquivFin I _)
  apply (Function.Bijective.of_comp_iff' e.bijective _).mp
  have he : e ∘ (AdicCompletion.of I B) =
      (fun x j => AdicCompletion.of I A (b x j)) := by
    funext x j
    simp only [Function.comp_apply,e,LinearEquiv.trans_apply,AdicCompletion.congr_apply,
      AdicCompletion.map_of,AdicCompletion.piEquivFin_apply,
      AdicCompletion.pi,LinearMap.pi_apply,LinearMap.proj_apply,LinearEquiv.coe_coe]
  rw [he]
  have h := AdicCompletion.of_bijective I A
  constructor
  · intro x y hxy
    exact b.injective (funext fun j => h.1 (congrFun hxy j))
  · intro y
    choose z hz using fun j => h.2 (y j)
    obtain ⟨x,rfl⟩ := b.surjective z
    exact ⟨x, funext hz⟩

lemma unit_card (k : Type*) [Field k] [Finite k] : IsUnit ((Nat.card k - 1 : ℕ) : k) := by
  letI := Fintype.ofFinite k
  rw [Nat.cast_sub (Nat.card_pos (α := k)),Nat.card_eq_fintype_card,
    FiniteField.cast_card_eq_zero,Nat.cast_one,zero_sub]
  exact isUnit_one.neg

set_option maxHeartbeats 900000 in
lemma lift_root (B : Type*) [CommRing B] [IsLocalRing B] [Finite (ResidueField B)]
    [IsAdicComplete (maximalIdeal B) B] :
    ∃ ζ : B, ζ ^ (Nat.card (ResidueField B) - 1) = 1 ∧
      IsPrimitiveRoot (residue B ζ) (Nat.card (ResidueField B) - 1) := by
  classical
  let k := ResidueField B
  let n := Nat.card k - 1
  letI := Fintype.ofFinite k
  obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := kˣ)).mp inferInstance
  have hp : IsPrimitiveRoot (u : k) n := by
    rw [IsPrimitiveRoot.coe_units_iff,IsPrimitiveRoot.iff_orderOf,hu,
      Nat.card_eq_fintype_card,Fintype.card_units]
    exact congrArg (· - 1) Nat.card_eq_fintype_card.symm
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)
  obtain ⟨x,hx⟩ := residue_surjective (R := B) (u:k)
  let f : B[X] := X^n - C 1
  have hh : f.eval x ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff]
    simp [f,hx,hp.pow_eq_one]
  have hd : IsUnit (residue B (f.derivative.eval x)) := by
    simp only [f,derivative_sub,derivative_C,sub_zero,derivative_X_pow,
      eval_mul,eval_natCast,eval_pow,eval_X,map_mul,map_natCast,map_pow,hx]
    exact (unit_card k).mul (u.isUnit.pow _)
  obtain ⟨z,hz,hzx⟩ := HenselianRing.is_henselian (I := maximalIdeal B) f
    (monic_X_pow_sub_C _ hn) x hh hd
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,hx] at hzx
  refine ⟨z, ?_, hzx.symm ▸ hp⟩
  simpa [Polynomial.IsRoot,f,sub_eq_zero,n,k] using hz
end NFLift
