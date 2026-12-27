/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_OrbitSize
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
open AddSubgroup

variable {G : Type w} [CommGroup G] [Fintype G] [MulAction G X]

def act (g : G) : (X → ℤ) →+ (X → ℤ) where
  toFun f x := f (g⁻¹ • x)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma act_one (g : G) (a : X) : act g (Pi.single a 1) = Pi.single (g • a) 1 := by
  ext b
  change (Pi.single a 1 : X → ℤ) (g⁻¹ • b) = _
  simp only [Pi.single_apply,inv_smul_eq_iff]

def gap (σ : G) : (X → ℤ) →+ (X → ℤ) := act σ - AddMonoidHom.id _
def total (G : Type w) [CommGroup G] [Fintype G] [MulAction G X] :
    (X → ℤ) →+ (X → ℤ) := ∑ g : G,act g

set_option maxHeartbeats 1200000 in
lemma gap_range (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) (g : G) (a : X) :
    Pi.single (g • a) (1:ℤ) - Pi.single a 1 ∈ (gap σ).range := by
  let H : Subgroup G :=
    { carrier := {h | ∀ x : X, Pi.single (h • x) (1:ℤ) - Pi.single x 1 ∈ (gap σ).range}
      one_mem' := by intro x;simp
      mul_mem' := by
        intro h k hh hk x
        rw [mul_smul,← sub_add_sub_cancel _ (Pi.single (k • x) (1:ℤ)) (Pi.single x 1)]
        exact (gap σ).range.add_mem (hh _) (hk _)
      inv_mem' := by
        intro h hh x
        have he := (gap σ).range.neg_mem (hh (h⁻¹ • x))
        rwa [smul_inv_smul,neg_sub] at he }
  have ht : Subgroup.zpowers σ ≤ H := Subgroup.zpowers_le.mpr (by
    intro x
    exact ⟨Pi.single x 1,by simp [gap,act_one]⟩)
  exact ht (hσ g) a

set_option maxHeartbeats 1200000 in
lemma gap_kernel (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ)
    (p : X → Y) (hp : Function.Surjective p)
    (ho : ∀ x y, p x = p y ↔ ∃ g : G,g • x = y) : (gap σ).ker = (pull p).range := by
  ext f
  change act σ f - f = 0 ↔ ∃ a,pull p a = f
  rw [sub_eq_zero]
  constructor
  · intro hf
    choose s hs using hp
    refine ⟨fun y => f (s y),funext fun x => ?_⟩
    obtain ⟨g,hg⟩ := (ho x _).mp (hs (p x)).symm
    change f (s (p x)) = f x
    rw [← hg]
    clear hg
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ g)
    have hi (a : X) : f (σ⁻¹ • a) = f a := congrFun hf a
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add,zpow_one,mul_comm,mul_smul,← hi (σ • _),inv_smul_smul]
      exact ih
    | pred i ih =>
      rw [sub_eq_add_neg,zpow_add,zpow_neg σ (1:ℤ),zpow_one,mul_comm,mul_smul,hi]
      exact ih
  · rintro ⟨a,rfl⟩
    ext x
    exact congrArg a ((ho _ _).mpr ⟨σ⁻¹,rfl⟩).symm

end NFGlobal
