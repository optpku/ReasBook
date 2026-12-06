/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Theorem 6.5.3: the order of an element and its cyclic subgroup

Shoup, Theorem 6.29 (carried under this item's label `Theorem 6.5.3`, §6.5 Cyclic groups). For an
element `a` of an abelian additive group `G`, if a positive `m` satisfies `m • a = 0`, then the
least such positive integer `n` is the order of `a`; in this case `z • a = 0` iff `n ∣ z`,
`z₁ • a = z₂ • a` iff `z₁ ≡ z₂ (mod n)`, and `⟨a⟩ = AddSubgroup.zmultiples a` consists of the
`n` distinct elements `0 • a, 1 • a, …, (n - 1) • a`. Otherwise `a` has infinite order, and every
element of `⟨a⟩` is `z • a` for a unique integer `z`.

Translation: the least positive annihilator `n` is `addOrderOf a`, "infinite order" is
`addOrderOf a = 0`, the cyclic subgroup `⟨a⟩` is `AddSubgroup.zmultiples a`, and "mod `n`" is
`Int.ModEq (addOrderOf a : ℤ)`, written `_ ≡ _ [PMOD (addOrderOf a : ℤ)]`. The reusable owners
are mathlib's `addOrderOf`, `AddSubgroup.zmultiples`, `finEquivZmultiples`, and
`Nat.card_zmultiples`; each source clause is stated atomically as a bridge to them.
-/

public section

universe u

namespace Ch6

/-- Theorem 6.5.3 (1): if `0 < m` and `m • a = 0`, while `n > 0` satisfies `n • a = 0` and no
positive `k < n` satisfies `k • a = 0`, then `n` is the order of `a`. -/
theorem addOrderOf_eq_of_isLeast_nsmul_eq_zero {G : Type u} [AddCommGroup G] (a : G) {m n : ℕ}
    (hm : 0 < m) (hkills : m • a = 0) (hnpos : 0 < n) (hnkills : n • a = 0)
    (hleast : ∀ k : ℕ, 0 < k → k < n → k • a ≠ 0) : addOrderOf a = n := by
  exact (addOrderOf_eq_iff hnpos).mpr ⟨hnkills, fun k hk hkp ↦ hleast k hkp hk⟩

/-- Theorem 6.5.3 (2): in the finite-order case, for every integer `z`, `z • a = 0` if and only if
the order of `a` divides `z`. -/
theorem zsmul_eq_zero_iff_addOrderOf_dvd {G : Type u} [AddCommGroup G] (a : G) (z : ℤ) :
    z • a = 0 ↔ (addOrderOf a : ℤ) ∣ z := by
  exact addOrderOf_dvd_iff_zsmul_eq_zero.symm

/-- Theorem 6.5.3 (3): in the finite-order case, for all integers `z₁` and `z₂`,
`z₁ • a = z₂ • a` if and only if `z₁ ≡ z₂ (mod n)`, where `n` is the order of `a`. -/
theorem zsmul_eq_zsmul_iff_modEq_addOrderOf {G : Type u} [AddCommGroup G] (a : G) (z₁ z₂ : ℤ) :
    z₁ • a = z₂ • a ↔ z₁ ≡ z₂ [PMOD (addOrderOf a : ℤ)] := by
  rw [AddCommGroup.modEq_iff_intModEq]
  exact zsmul_eq_zsmul_iff_modEq (x := a)
/-- Theorem 6.5.3 (4): in the finite-order case, the cyclic subgroup `⟨a⟩` has exactly
`addOrderOf a` elements, so the elements `0 • a, 1 • a, …, (n - 1) • a` are `n` distinct
elements. -/
theorem card_zmultiples_eq_addOrderOf {G : Type u} [AddCommGroup G] (a : G) :
    Nat.card (AddSubgroup.zmultiples a) = addOrderOf a := by
  exact Nat.card_zmultiples a

/-- Theorem 6.5.3 (5): if no positive integer `m` satisfies `m • a = 0`, then `a` has infinite
order. -/
theorem addOrderOf_eq_zero_of_forall_nsmul_ne_zero {G : Type u} [AddCommGroup G] (a : G)
    (h : ∀ m : ℕ, 0 < m → m • a ≠ 0) : addOrderOf a = 0 := by
  by_contra hne
  exact h (addOrderOf a) (Nat.pos_of_ne_zero hne) (addOrderOf_nsmul_eq_zero a)

/-- Theorem 6.5.3 (6): in the infinite-order case, the map `z ↦ z • a` is injective, so every
element of `⟨a⟩` has a unique integral multiple expression. -/
theorem zsmul_injective_of_addOrderOf_eq_zero {G : Type u} [AddCommGroup G] (a : G)
    (ha : addOrderOf a = 0) : Function.Injective fun z : ℤ ↦ z • a := by
  exact injective_zsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp ha)

/-- Theorem 6.5.3 (7): in the infinite-order case, `⟨a⟩` is exactly the set of all integral
multiples `z • a` of `a`. -/
theorem zmultiples_eq_range_zsmul_of_addOrderOf_eq_zero {G : Type u} [AddCommGroup G] (a : G)
    (ha : addOrderOf a = 0) : (AddSubgroup.zmultiples a : Set G) = Set.range fun z : ℤ ↦ z • a := by
  ext g
  exact AddSubgroup.mem_zmultiples_iff

/-- Theorem 6.5.3 (8): in the infinite-order case, every element `g` of `⟨a⟩` is expressible as
`g = z • a` for a unique integer `z`. -/
theorem existsUnique_zsmul_eq_of_addOrderOf_eq_zero {G : Type u} [AddCommGroup G] (a : G)
    (ha : addOrderOf a = 0) {g : G} (hg : g ∈ AddSubgroup.zmultiples a) :
    ∃! z : ℤ, g = z • a := by
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
  exact ⟨z, hz.symm, fun _ h ↦
    zsmul_injective_of_addOrderOf_eq_zero a ha (h.symm.trans hz.symm)⟩

/-- At positive order the listed multiples enumerate the subgroup without repetitions. -/
theorem finite_order_multiples (G : Type u) [AddCommGroup G] (a : G)
    (ha : 0 < addOrderOf a) :
    (Set.range fun i : Fin (addOrderOf a) => i.val • a) =
      (AddSubgroup.zmultiples a : Set G) ∧
      Function.Injective (fun i : Fin (addOrderOf a) => i.val • a) := by
  have hfin : IsOfFinAddOrder a := addOrderOf_pos_iff.mp ha
  let e := finEquivZMultiples hfin
  have he (i : Fin (addOrderOf a)) : ((e i : AddSubgroup.zmultiples a) : G) = i.val • a :=
    congrArg Subtype.val (finEquivZMultiples_apply hfin (n := i))
  constructor
  · ext g
    constructor
    · rintro ⟨i, rfl⟩
      change i.val • a ∈ AddSubgroup.zmultiples a
      rw [← he]
      exact (e i).property
    · intro hg
      refine ⟨e.symm ⟨g, hg⟩, ?_⟩
      change (e.symm ⟨g, hg⟩).val • a = g
      rw [← he, Equiv.apply_symm_apply]
  · intro i j h
    exact e.injective (Subtype.ext ((he i).trans (h.trans (he j).symm)))

end Ch6

end

-- Canonical mathlib owners reused by Theorem 6.5.3.
#check @addOrderOf
#check @addOrderOf_eq_iff
#check @AddSubgroup.zmultiples
#check @AddSubgroup.mem_zmultiples_iff
#check @finEquivZMultiples
#check @finEquivZMultiples_apply
#check @addOrderOf_dvd_iff_zsmul_eq_zero
#check @addOrderOf_dvd_sub_iff_zsmul_eq_zsmul
#check @zsmul_eq_zsmul_iff_modEq
#check @Nat.card_zmultiples
#check @injective_zsmul_iff_not_isOfFinAddOrder
