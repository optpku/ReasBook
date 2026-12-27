/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Trace
public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Transform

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

def rot (σ : G) (i : ZMod p) := B (σ^i.val)
def turn (τ : G) (k : Fin q) := B (τ^k.val)

lemma rot_sum {σ : G} (ho : orderOf σ = p) (x : V) :
    ∑ i : ZMod p,rot B σ i x = traceH B (zpowers σ) x := by
  rw [tr_zpowers B ho,← Equiv.sum_comp (ZMod.finEquiv p).toEquiv]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((ZMod.finEquiv p) i).val = i.val := by
    cases p with
    | zero => have := (Fact.out : Nat.Prime 0).ne_zero;contradiction
    | succ n => rfl
  change B (σ ^ ((ZMod.finEquiv p) i).val) x = _
  rw [he]

lemma rot_add {σ : G} (ho : orderOf σ = p) (i j : ZMod p) (x : V) :
    rot B σ i (rot B σ j x) = rot B σ (i+j) x := by
  unfold rot
  have h (n : ℕ) : σ^(n%p) = σ^n := by rw [← ho,pow_mod_orderOf]
  rw [ZMod.val_add,h,pow_add,map_mul]
  rfl

set_option maxHeartbeats 1200000 in
lemma conjugate {σ τ : G} {c : ℕ} (ho : orderOf σ = p) (hr : τ * σ * τ⁻¹ = σ ^ c)
    (n : ℕ) (i : ZMod p) (x : V) :
    B (τ^n) (rot B σ i x) = rot B σ ((c:ZMod p)^n*i) (B (τ^n) x) := by
  have h (j : ℕ) : τ^j*σ*(τ^j)⁻¹ = σ^(c^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_inv_rev,← mul_assoc,show τ * τ^j * σ * (τ^j)⁻¹ =
        τ * (τ^j * σ * (τ^j)⁻¹) by simp [mul_assoc],ih]
      change (MulAut.conj τ) (σ^(c^j)) = _
      rw [map_pow,MulAut.conj_apply,hr,← pow_mul,← pow_succ']
  have hx : τ^n*σ^i.val = σ^(((c:ZMod p)^n*i).val)*τ^n := by
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj (τ^n) (σ^i.val) = _
    rw [map_pow,MulAut.conj_apply,h,← pow_mul,← Nat.cast_pow,show ((↑(c^n) : ZMod p) * i) = ↑(c^n*i.val) by rw [Nat.cast_mul,ZMod.natCast_zmod_val], ZMod.val_natCast]
    exact (congrArg (fun t => σ^((c^n*i.val)%t)) ho.symm |>.trans (pow_mod_orderOf _ _)).symm
  unfold rot
  exact congrArg (fun a => a x) ((map_mul B _ _).symm.trans ((congrArg B hx).trans (map_mul B _ _)))

lemma twisted {σ τ : G} {g : ℕ} (hg : IsPrimitiveRoot (g : ZMod p) (p - 1))
    (hs : s * q = p - 1) (ho : orderOf σ = p) (hr : τ * σ * τ⁻¹ = σ ^ (g ^ s))
    (e : Fin q) (he : e.val = 0) (k : Fin q) (j : Fin s) (i : ZMod p) (y : V) :
    turn B τ k (rot B σ ((powers hg hs (j,e)).val * i) y) =
       rot B σ ((powers hg hs (j,k)).val * i) (turn B τ k y) := by
  rw [powers_apply,powers_apply,he,pow_zero,one_mul,turn,conjugate B ho hr,Nat.cast_pow,mul_assoc]

end NFMeta
