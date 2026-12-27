/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Trace
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public noncomputable section
universe u v w
namespace NFMeta
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Finset
variable {p q s : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {V : Type w}
    [AddCommGroup V] [Module R V]

open Subgroup
open scoped Pointwise
variable {G : Type v} [Group G] [Fintype G] (B : Representation R G V)

def W (σ : G) := LinearMap.ker (traceH B (zpowers σ))
def Y (σ τ : G) := W B σ ⊓ B.fixedBy τ

set_option maxHeartbeats 1200000 in
lemma split (K U : Submodule R V) (hd : ∀ x ∈ K, x ∈ U → x = (0 : V))
    (hs : ∀ x : V,∃ y ∈ K, x-y ∈ U) :
    Nonempty (↥U ≃+ (V ⧸ K)) ∧ Nonempty (V ≃+ ↥K × ↥U) := by
  let f := K.mkQ.comp U.subtype
  let g := K.subtype.coprod U.subtype
  constructor
  · refine ⟨(LinearEquiv.ofBijective f ⟨?_,?_⟩).toAddEquiv⟩
    · apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      exact Subtype.ext (hd _ ((Submodule.Quotient.mk_eq_zero K).mp hx) x.property)
    · intro a
      obtain ⟨x,rfl⟩ := K.mkQ_surjective a
      obtain ⟨y,hy,h⟩ := hs x
      exact ⟨⟨x-y,h⟩,show K.mkQ (x-y) = _ by rw [map_sub,show K.mkQ y = 0 from
        (Submodule.Quotient.mk_eq_zero K).mpr hy,sub_zero]⟩
  · refine ⟨(LinearEquiv.ofBijective g ⟨?_,?_⟩).symm.toAddEquiv⟩
    · apply (injective_iff_map_eq_zero g).mpr
      rintro ⟨a,b⟩ he
      change a.val + b.val = 0 at he
      have h : a.val = 0 := hd _ a.property (by rw [eq_neg_of_add_eq_zero_left he];exact U.neg_mem b.property)
      rw [h,zero_add] at he
      exact Prod.ext (Subtype.ext h) (Subtype.ext he)
    · intro x
      obtain ⟨y,hy,h⟩ := hs x
      exact ⟨(⟨y,hy⟩,⟨x-y,h⟩),show y+(x-y) = x by abel⟩

set_option maxHeartbeats 1200000 in
lemma decomp {σ : G} (ho : orderOf σ = p) (hu : IsUnit (p : R)) :
    (∀ x ∈ B.fixedBy σ,x ∈ W B σ → x = (0:V)) ∧
    ∀ x : V,∃ y ∈ B.fixedBy σ, x-y ∈ W B σ := by
  constructor
  · intro x hx h
    apply hu.smul_eq_zero.mp
    rw [← ho,← tr_of_fixed B hx]
    exact h
  · intro x
    let r : R := ↑(hu.unit⁻¹)
    let y := r • traceH B (zpowers σ) x
    have hy : y ∈ B.fixedBy σ := (B.fixedBy σ).smul_mem _ (tr_fixed B σ x)
    refine ⟨y,hy,?_⟩
    change traceH B (zpowers σ) (x-y) = 0
    rw [map_sub,tr_of_fixed B hy,ho]
    unfold y
    rw [smul_smul,show (p:R)*r = 1 from hu.mul_val_inv,one_smul,sub_self]

end NFMeta
