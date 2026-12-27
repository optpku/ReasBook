/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Inverse
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public noncomputable section
universe u v w
namespace NFMeta
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Finset
variable {p q s : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {V : Type w}
    [AddCommGroup V] [Module R V]

variable (A : ZMod p → Module.End R V) (T : Fin q → Module.End R V)
    (C : Fin s × Fin q ≃ Punct p) (e : Fin q)

set_option maxHeartbeats 1200000 in
lemma transform (h₀ : ∀ y, A 0 y = y) (ha : ∀ i j y, A i (A j y) = A (i + j) y)
    (ht : ∀ k j i y, T k (A ((C (j, e)).val * i) y) =
       A ((C (j, k)).val * i) (T k y))
    (he : ∀ y, T e y = y) (hu : IsUnit (p : R))
    (W Y : Submodule R V) (hY : Y ≤ W)
    (hW : ∀ x ∈ W, ∑ i, A i x = 0)
    (hA : ∀ i x, x ∈ W → A i x ∈ W) (hB : ∀ k x, x ∈ W → T k x ∈ W)
    (hN : ∀ x ∈ W, ∑ k, T k x ∈ Y) (hF : ∀ x ∈ Y, ∀ k, T k x = x) :
    Nonempty ((Fin s → W) ≃+ (Punct p → Y)) := by
  have hf (v : Fin s → W) (i : Punct p) : forward A T C (fun j => v j) i ∈ Y := by
    change (∑ t : Fin s × Fin q,
      (A ((C t).val*i.val) (T t.2 (v t.1)) - T t.2 (v t.1))) ∈ Y
    rw [Fintype.sum_prod_type]
    refine Y.sum_mem fun j _ => ?_
    have h := hN (A ((C (j,e)).val*i.val) (v j) - v j)
      (W.sub_mem (hA _ _ (v j).property) (v j).property)
    simp only [map_sub,ht] at h
    exact h
  let f : (Fin s → W) →+ (Punct p → Y) :=
    { toFun v i := ⟨_,hf v i⟩
      map_zero' := by
        funext i;apply Subtype.ext
        exact congrFun (map_zero (forward A T C)) i
      map_add' v w := by
        funext i;apply Subtype.ext
        exact congrFun (map_add (forward A T C) (fun j => (v j : V)) (fun j => (w j : V))) i }
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    have ht' : forward A T C (fun j => (v j:V)) = 0 := funext fun i => congrArg Subtype.val (congrFun hv i)
    have h := left A T C e h₀ ha he (fun j => (v j:V)) (fun j k => hW _ (hB k _ (v j).property))
    rw [ht',map_zero] at h
    funext j
    apply Subtype.ext
    have hj : p • (v j:V) = 0 := congrFun h.symm j
    rw [← Nat.cast_smul_eq_nsmul R] at hj
    exact hu.smul_eq_zero.mp hj
  · intro y
    let z := backward A C e (fun j => (y j:V))
    have hz (j) : z j ∈ W :=
      W.sum_mem fun i _ => hA _ _ (hY (y i).property)
    let r : R := ↑(hu.unit⁻¹)
    refine ⟨fun j => ⟨_,W.smul_mem r (hz j)⟩,?_⟩
    have h : forward A T C z = p • (fun j => (y j:V)) :=
      right A T C e h₀ ha ht _ (fun i => hW _ (hY (y i).property)) (fun i => hF _ (y i).property)
    funext i
    apply Subtype.ext
    change forward A T C (r • z) i = (y i:V)
    rw [map_smul,h,← Nat.cast_smul_eq_nsmul R,smul_smul,
      show r*(p:R) = 1 from hu.val_inv_mul,one_smul]

end NFMeta
