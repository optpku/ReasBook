/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Invariance
public import NumberFields_Keune_2023.Ch12.Remark_12_45_Improve

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open Filter Topology
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible]

set_option maxHeartbeats 1200000 in
lemma action_continuous (hv : ∀ (g : G) (x : E), v (g • x) = v x) (g : G) :
    Continuous (fun x : E => g • x) := by
  apply continuous_of_tendsto_nhds_zero (MulSemiringAction.toRingEquiv G E g)
  rw [((IsValuativeTopology.hasBasis_nhds_zero' E).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero' E))]
  intro γ hγ
  obtain ⟨a,rfl⟩ := ValuativeRel.valuation_surjective γ
  refine ⟨_,hγ,?_⟩
  intro x hx
  have he (b : E) : valuation E b < valuation E a ↔ v b < v a := by
    rw [lt_iff_not_ge,lt_iff_not_ge,← (valuation E).vle_iff_le,← v.vle_iff_le]
  exact (he (g • x)).mpr (by rw [hv];exact (he x).mp hx)

lemma open_levels (hv : Function.Surjective v) (U : AddSubgroup E)
    (h : ∃ r : ℤᵐ⁰, 0 < r ∧ ∀ x, v x ≤ r → x ∈ U) : IsOpen (U : Set E) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨a,rfl⟩ := hv r
  apply U.isOpen_of_mem_nhds (g := 0)
  apply (IsValuativeTopology.hasBasis_nhds_zero' E).mem_iff.mpr
  refine ⟨valuation E a,(map_ne_zero _).mpr ((map_ne_zero v).mp hr.ne'),?_⟩
  intro x hx
  exact h x (v.vle_iff_le.mp ((valuation E).vle_iff_le.mpr (le_of_lt hx)))

set_option maxHeartbeats 1200000 in
lemma exact_limit (L : ℕ → AddSubgroup E) (ha : Antitone L)
    (ho : ∀ n, IsOpen (L n : Set E))
    (hi : ∀ x, x ∈ L 0 → v x < 1)
    (hz : ∀ x, (∀ n, x ∈ L n) → x = 0)
    (f : E → E) (hf : Continuous f) (h₀ : f 1 ∈ L 0)
    (h : ∀ n y, y - 1 ∈ L 0 → f y ∈ L n → ∃ z, z - 1 ∈ L 0 ∧ f z ∈ L (n + 1)) :
    ∃ z,z-1 ∈ L 0 ∧ f z = 0 := by
  let S := fun n => {x : E | x-1 ∈ L 0 ∧ f x ∈ L n}
  have hn (n) : (S n).Nonempty := by
    induction n with
    | zero => exact ⟨1,by simp,h₀⟩
    | succ n ih => obtain ⟨x,hx,hf⟩ := ih; exact h n x hx hf
  have hc (n) : IsClosed (S n) :=
    (((L 0).isClosed_of_isOpen (ho 0)).preimage (continuous_id.sub continuous_const)).inter
      (((L n).isClosed_of_isOpen (ho n)).preimage hf)
  have hcomp : IsCompact (S 0) := by
    apply (IsNonarchimedeanLocalField.isCompact_closedBall E 1).of_isClosed_subset (hc 0)
    intro x hx
    apply (valuation E).vle_one_iff.mp
    apply v.vle_one_iff.mpr
    simpa using v.map_add_le (hi _ hx.1).le (le_of_eq (map_one v))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n _ h => ⟨h.1,ha (Nat.le_succ n) h.2⟩) hn hcomp hc
  exact ⟨x,(Set.mem_iInter.mp hx 0).1,hz _ fun n => (Set.mem_iInter.mp hx n).2⟩

end NFLocal
