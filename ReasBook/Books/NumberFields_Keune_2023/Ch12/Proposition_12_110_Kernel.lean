/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Split
public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Conjugation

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

variable {g : ℕ} {σ τ : G}
    (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (hs : s * q = p - 1)
    (ho : orderOf σ = p) (ht : orderOf τ = q) (hr : τ * σ * τ⁻¹ = σ ^ (g ^ s))
    (hgen : closure ({σ, τ} : Set G) = ⊤) (hu : IsUnit (p : R))

include hr in
lemma tr_to_Y (x : V) (hx : x ∈ W B σ) : traceH B (zpowers τ) x ∈ Y B σ τ := by
  refine ⟨?_,tr_fixed B τ x⟩
  change traceH B (zpowers σ) _ = 0
  rw [tr_tr_comm B (normalizes hr),show traceH B (zpowers σ) x = 0 from hx,map_zero]

set_option maxHeartbeats 1200000 in
include hg hs ho ht hr hu in
lemma equiv_Y : Nonempty ((Fin s → W B σ) ≃+ (Fin (p-1) → Y B σ τ)) := by
  let e : Fin q := ⟨0,ht ▸ orderOf_pos τ⟩
  obtain ⟨f⟩ := transform (rot B σ) (turn B τ) (powers hg hs) e
    (fun y => by simp [rot]) (rot_add B ho) (twisted B hg hs ho hr e rfl)
    (fun y => by simp [turn,e]) hu (W B σ) (Y B σ τ) inf_le_left
    (fun x hx => (rot_sum B ho x).trans hx)
    (fun i x hx => (tr_invariant B σ _ (npow_mem_zpowers σ i.val) x).trans hx)
    (fun k x hx => (tr_comm B _ (normalizes hr (npow_mem_zpowers τ k.val)) x).trans
      (by rw [show traceH B (zpowers σ) x = 0 from hx,map_zero]))
    (fun x hx => by
      have h := tr_to_Y B hr x hx
      rwa [tr_zpowers B ht] at h)
    (fun x hx k => hx.2 ⟨_,npow_mem_zpowers τ k.val⟩)
  let a := Fintype.equivFinOfCardEq (punct_card (p := p))
  refine ⟨f.trans
    { toFun := fun b i => b (a.symm i), invFun := fun b i => b (a i),
      left_inv := ?_, right_inv := ?_, map_add' := fun _ _ => rfl }⟩
  · intro b; ext i; simp
  · intro b; ext i; simp

set_option maxHeartbeats 1200000 in
include hg hs ho ht hr in
lemma Y_in_norm : Y B σ τ ≤ B.normImage (zpowers τ) := by
  intro y hy
  let e : Fin q := ⟨0,ht ▸ orderOf_pos τ⟩
  let C := powers hg hs
  have h (k : Fin q) (j : Fin s) :
      turn B τ k (rot B σ (C (j,e)).val y) = rot B σ (C (j,k)).val y := by
    have hh := twisted B hg hs ho hr e rfl k j 1 y
    rw [mul_one,mul_one,show turn B τ k y = y from hy.2 ⟨_,npow_mem_zpowers τ k.val⟩] at hh
    exact hh
  rw [norm_image]
  refine ⟨-(∑ j : Fin s,rot B σ (C (j,e)).val y),?_⟩
  rw [map_neg,map_sum,neg_eq_iff_eq_neg]
  have H (j : Fin s) : traceH B (zpowers τ) (rot B σ (C (j,e)).val y) =
      ∑ k : Fin q,rot B σ (C (j,k)).val y := by
    rw [tr_zpowers B ht]
    exact sum_congr rfl (fun k _ => h k j)
  have H' := rot_sum B ho y
  rw [show traceH B (zpowers σ) y = 0 from hy.1,
    Fintype.sum_eq_add_sum_subtype_ne _ 0,show rot B σ (0:ZMod p) y = y by simp [rot]] at H'
  simp_rw [H]
  rw [← Fintype.sum_prod_type' (fun j k => rot B σ (C (j,k)).val y)]
  exact (Equiv.sum_comp C (fun i => rot B σ i.val y)).trans (eq_neg_of_add_eq_zero_right H')

end NFMeta
