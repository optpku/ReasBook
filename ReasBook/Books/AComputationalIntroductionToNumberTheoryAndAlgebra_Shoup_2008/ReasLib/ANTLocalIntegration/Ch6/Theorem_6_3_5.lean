/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Index

/-!
# Theorem 6.3.5: index formulas

Shoup, section 6.3 (labelled Theorem 6.3.5 here): for a finite abelian group `G` and a subgroup
`H`, the index `[G : H]` equals `|G| / |H|`. Moreover, if `K` is a subgroup of `H`, then
`[G : K] = [G : H] * [H : K]`.

Translation. The index `[G : H]` is mathlib's `AddSubgroup.index H`, the order `|G|` is
`Nat.card G`, and the relative index `[H : K]` is `H.relIndex K`. The two clauses are stated
atomically, each as a thin specialized viewpoint on the general mathlib facts
`AddSubgroup.index_mul_card` and `AddSubgroup.relIndex_mul_relIndex`.
-/

@[expose] public section

universe u

namespace Ch6

/-- Theorem 6.3.5 (1): for a finite abelian group `G` and a finite subgroup `H`, the index
`[G : H] = H.index` equals `|G| / |H| = Nat.card G / Nat.card H`. -/
theorem index_eq_card_div {G : Type u} [AddCommGroup G] [Finite G] (H : AddSubgroup G)
    [Finite H] : H.index = Nat.card G / Nat.card H :=
  by
    rw [← H.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]

/-- Theorem 6.3.5 (2): for an abelian group `G` and subgroups `K ≤ H`, the index
`[G : K] = K.index` equals the product `[G : H] * [H : K] = H.relIndex ⊤ * K.relIndex H`. -/
theorem index_eq_relIndex_mul_relIndex {G : Type u} [AddCommGroup G] (H K : AddSubgroup G)
    (hKH : K ≤ H) : K.index = H.relIndex ⊤ * K.relIndex H :=
  by
    rw [AddSubgroup.relIndex_top_right, mul_comm]
    exact (AddSubgroup.relIndex_mul_index hKH).symm

/-- Bridge view: the index `[G : H]` is the relative index of `H` inside the whole group,
`H.index = H.relIndex ⊤`. -/
theorem index_eq_relIndex_top {G : Type u} [AddCommGroup G] (H : AddSubgroup G) :
    H.index = H.relIndex ⊤ :=
  (AddSubgroup.relIndex_top_right H).symm

end Ch6

end
