/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Difference

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

set_option maxHeartbeats 1200000 in
lemma prod_compare {ι : Type*} (U V W : AddSubgroup E) (hm : ∀ x ∈ V, ∀ y ∈ U, x * y ∈ W)
    (s : Finset ι) (f g : ι → E) (hg : ∀ i, g i - 1 ∈ U) (hf : ∀ i, f i - 1 ∈ U)
    (hd : ∀ i, f i - g i ∈ V) (hw : W ≤ V) (hu : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U) :
    (∏ i ∈ s,f i) - (∏ i ∈ s,g i) - ∑ i ∈ s,(f i - g i) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha]
    have h : (∏ i ∈ s,g i)-1 ∈ U := by
      simpa using U.add_mem (prod_linear U U hu s g hg le_rfl)
        (U.sum_mem (t := s) fun i _ => hg i)
    have h' : (∏ i ∈ s,f i)-(∏ i ∈ s,g i) ∈ V := by
      simpa using V.add_mem (hw ih) (V.sum_mem (t := s) fun i _ => hd i)
    convert W.add_mem (W.add_mem (hm _ (hd a) _ h) (hm _ h' _ (hf a))) ih using 1
    ring

def prodG (G : Type) [CommGroup G] [Fintype G] [MulSemiringAction G E] (x : E) := ∏ g : G, g • x

lemma prodG_invariant (x : E) (g : G) : g • prodG G x = prodG G x := by
  change (MulSemiringAction.toRingEquiv G E g) (∏ h : G,h • x) = _
  rw [map_prod]
  exact (Finset.prod_congr rfl (fun h _ => (mul_smul g h x).symm)).trans
    (Equiv.prod_comp (Equiv.mulLeft g) (fun h => h • x))

variable (L : ℕ → AddSubgroup E) (ha : Antitone L)
    (hs : ∀ n x, x ∈ L n → ∀ g : G, g • x ∈ L n)
    (hm : ∀ n x, x ∈ L n → ∀ y, y ∈ L 0 → x * y ∈ L (n + 1))

set_option maxHeartbeats 1200000 in
include ha hs hm in
lemma compare (n : ℕ) (x y : E) (hx : x - 1 ∈ L 0) (hy : y - 1 ∈ L 0) (h : x - y ∈ L n) :
    prodG G x - prodG G y - (∑ g : G, g • (x-y)) ∈ L (n+1) := by
  simp only [smul_sub]
  exact prod_compare _ _ _ (hm n) _ (fun g : G => g • x) (fun g => g • y)
    (fun g => by simpa [smul_sub,smul_one] using hs 0 _ hy g) (fun g => by simpa [smul_sub,smul_one] using hs 0 _ hx g)
    (fun g => by simpa [smul_sub,smul_one] using hs n _ h g) (ha (Nat.le_succ _))
    (fun a h b e => ha (Nat.zero_le 1) (hm 0 a h b e))

include ha hm in
lemma mul_close {x y : E} (hx : x - 1 ∈ L 0) (hy : y - 1 ∈ L 0) : x * y - 1 ∈ L 0 := by
  convert (L 0).add_mem ((L 0).add_mem hx hy) (ha (Nat.zero_le 1) (hm 0 _ hx _ hy)) using 1
  ring

end NFLocal
