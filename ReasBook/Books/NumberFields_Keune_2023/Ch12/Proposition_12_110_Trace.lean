/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Complement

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

lemma tr_fixed (a : G) (x : V) : traceH B (zpowers a) x ∈ B.fixedBy a := by
  intro g
  exact Representation.self_norm_apply (B.comp (zpowers a).subtype) g x

open scoped Classical in
lemma tr_of_fixed {a : G} {x : V} (hx : x ∈ B.fixedBy a) :
    traceH B (zpowers a) x = (orderOf a : R) • x := by
  rw [trace_apply]
  have h (g : zpowers a) : B g x = x := hx g
  simp only [h,Finset.sum_const,card_univ,Fintype.card_zpowers,Nat.cast_smul_eq_nsmul]

lemma tr_invariant (a : G) (g : G) (hg : g ∈ zpowers a) (x : V) :
    traceH B (zpowers a) (B g x) = traceH B (zpowers a) x :=
  Representation.norm_self_apply (B.comp (zpowers a).subtype) ⟨g,hg⟩ x

set_option maxHeartbeats 1200000 in
open scoped Classical in
lemma tr_comm {H : Subgroup G} (g : G) (hg : g ∈ normalizer H) (x : V) :
    traceH B H (B g x) = B g (traceH B H x) := by
  let e : H ≃ H :=
    { toFun := fun h => ⟨g*h.val*g⁻¹,(mem_normalizer_iff.mp hg _).mp h.property⟩
      invFun := fun h => ⟨g⁻¹*h.val*g,(mem_normalizer_iff''.mp hg _).mp h.property⟩
      left_inv := fun h => Subtype.ext (by change g⁻¹*(g*h.val*g⁻¹)*g = h.val;group)
      right_inv := fun h => Subtype.ext (by change g*(g⁻¹*h.val*g)*g⁻¹ = h.val;group) }
  rw [trace_apply,trace_apply,map_sum,← Equiv.sum_comp e (fun i : H => B i (B g x))]
  apply Finset.sum_congr rfl
  intro i _
  change B (g*i.val*g⁻¹) (B g x) = _
  simp [map_mul]

open scoped Classical in
lemma tr_tr_comm {H K : Subgroup G} (h : K ≤ normalizer H) (x : V) :
    traceH B H (traceH B K x) = traceH B K (traceH B H x) := by
  rw [trace_apply B K,trace_apply B K,map_sum]
  exact sum_congr rfl fun i _ => tr_comm B i (h i.property) x

open scoped Classical in
lemma tr_top (g : G) (x : V) : B g (traceH B ⊤ x) = traceH B ⊤ x :=
  Representation.self_norm_apply (B.comp (⊤ : Subgroup G).subtype) ⟨g,mem_top g⟩ x

open scoped Classical in
lemma tr_zpowers {a : G} (ha : orderOf a = q) (x : V) :
    traceH B (zpowers a) x = ∑ i : Fin q,B (a^i.val) x := by
  subst q
  rw [trace_apply]
  exact (Equiv.sum_comp (finEquivZPowers (isOfFinOrder_of_finite a)) (fun h => B h.val x)).symm

end NFMeta
