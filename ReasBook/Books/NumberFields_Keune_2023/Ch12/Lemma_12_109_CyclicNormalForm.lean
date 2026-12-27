/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import NumberFields_Keune_2023.Ch12.Remark_12_107_NormElement

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u v w

namespace MonoidAlgebra.CyclicNormalForm

section GroupRing

variable {G : Type v} [Group G] [Fintype G]

/-- The element `1 - σ` of the group ring, acting by left multiplication. -/
def cyclicNonidentity (R : Type u) [CommRing R] (σ : G) : R[G] := 1 - single σ 1

/-- The weighted sum of the first `n - 1` powers of the generator, scaled by the
inverse of the specified unit. The unit represents `n = Nat.card G` in the application. -/
def cyclicNormalFormElement (R : Type u) [CommRing R] (r : Rˣ) (σ : G) : R[G] :=
  (↑(r⁻¹) : R) • ∑ j ∈ Finset.range (Nat.card G - 1),
    ∑ i ∈ Finset.range (j + 1), (of R G σ) ^ i

def cyclicNormalForm (R : Type u) [CommRing R] (r : Rˣ) (σ : G) : R[G] →ₗ[R] R[G] :=
  LinearMap.mulLeft R (cyclicNormalFormElement R r σ)

/-- The first step in the telescoping computation, expanding multiplication by `1 - σ`. -/
theorem cyclicNonidentity_mul_cyclicNormalFormElement
    (R : Type u) [CommRing R] (r : Rˣ) (σ : G) :
    cyclicNonidentity R σ * cyclicNormalFormElement R r σ =
      cyclicNormalFormElement R r σ -
        single σ (1 : R) * cyclicNormalFormElement R r σ := by
  rw [cyclicNonidentity, sub_mul, one_mul]

private theorem normElementMap_eq_sum_powers
    (R : Type u) [CommRing R] (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    normElementMap R (Subgroup.zpowers σ) =
      ∑ i ∈ Finset.range (Nat.card G), (of R G σ) ^ i := by
  classical
  let e : Subgroup.zpowers σ ≃ G :=
    { toFun := Subtype.val
      invFun := fun g => ⟨g, hgen g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : orderOf σ = Nat.card G := (Nat.card_zpowers σ).symm.trans (Nat.card_congr e)
  unfold normElementMap
  rw [← hcard, ← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (finEquivZPowers (isOfFinOrder_of_finite σ))
  intro i
  rw [finEquivZPowers_apply, ← map_pow, of_apply]

private theorem cyclicNormalForm_identity
    (R : Type u) [CommRing R] (r : Rˣ) (σ : G) (hr : (r : R) = Nat.card G)
    (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    cyclicNonidentity R σ * cyclicNormalFormElement R r σ =
      1 - (↑(r⁻¹) : R) • normElementMap R (Subgroup.zpowers σ) := by
  let s := of R G σ
  let n := Nat.card G
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel Nat.card_pos
  have hgeom (j : ℕ) : (1 - s) * (∑ i ∈ Finset.range j, s ^ i) = 1 - s ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
      abel
  have htel :
      (1 - s) * (∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j + 1), s ^ i) =
        (n : R[G]) - normElementMap R (Subgroup.zpowers σ) := by
    rw [Finset.mul_sum]
    simp only [hgeom, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
    rw [normElementMap_eq_sum_powers R σ hgen]
    change _ = (n : R[G]) - ∑ i ∈ Finset.range n, s ^ i
    conv_rhs => rw [← hn, Finset.sum_range_succ']
    rw [Nat.cast_add, Nat.cast_one, pow_zero]
    abel
  change (1 - s) * ((↑(r⁻¹) : R) •
    (∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j + 1), s ^ i)) = _
  rw [mul_smul_comm, htel, smul_sub]
  congr 1
  have hinv : (↑(r⁻¹) : R) * (n : R) = 1 := by
    rw [show (n : R) = (r : R) from hr.symm]
    exact Units.inv_mul r
  rw [← map_natCast (algebraMap R R[G]), Algebra.algebraMap_eq_smul_one, smul_smul, hinv, one_smul]

/-- The weighted preimage identity for an element annihilated by the cyclic norm. -/
theorem cyclicNonidentity_mul_cyclicNormalFormElement_apply
    (R : Type u) [CommRing R] (r : Rˣ) (σ : G) (hr : (r : R) = Nat.card G)
    (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) (a : R[G])
    (ha : normElementMap R (Subgroup.zpowers σ) * a = 0) :
    cyclicNonidentity R σ * (cyclicNormalFormElement R r σ * a) = a := by
  rw [← mul_assoc, cyclicNormalForm_identity R r σ hr hgen, sub_mul, one_mul,
    smul_mul_assoc, ha, smul_zero, sub_zero]

end GroupRing

section SourceFacing

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [Fintype G]
variable {V : Type w} [AddCommGroup V] [Module R V] [Module R[G] V] [IsScalarTower R R[G] V]

/-- The operator `1 - σ` on a cyclic group-ring module killed by the norm is surjective. -/
theorem cyclicOneSubsurjective_of_norm_eq_zero
    (σ : G) (hgen : ∀ x : G, x ∈ Subgroup.zpowers σ)
    (hinv : IsUnit (Nat.card G : R))
    (hnorm : ∀ v : V, (normElementMap R (Subgroup.zpowers σ)) • v = 0) :
    Function.Surjective
      (DistribSMul.toLinearMap R V (cyclicNonidentity R σ) : V →ₗ[R] V) := by
  obtain ⟨r, hr⟩ := hinv
  intro a
  refine ⟨cyclicNormalFormElement R r σ • a, ?_⟩
  change cyclicNonidentity R σ • (cyclicNormalFormElement R r σ • a) = a
  rw [← mul_smul, cyclicNormalForm_identity R r σ hr hgen, sub_smul, one_smul,
    smul_assoc, hnorm, smul_zero, sub_zero]

/-- The range of `1 - σ` on a module killed by the cyclic norm is the whole module. -/
theorem linearMap_mulLeft_cyclicNonidentity_surjective
    (σ : G) (hgen : ∀ x : G, x ∈ Subgroup.zpowers σ)
    (hinv : IsUnit (Nat.card G : R))
    (hnorm : ∀ v : V, (normElementMap R (Subgroup.zpowers σ)) • v = 0) :
    LinearMap.range
      (DistribSMul.toLinearMap R V (cyclicNonidentity R σ) : V →ₗ[R] V) = ⊤ :=
  LinearMap.range_eq_top.mpr (cyclicOneSubsurjective_of_norm_eq_zero σ hgen hinv hnorm)

end SourceFacing

end MonoidAlgebra.CyclicNormalForm
