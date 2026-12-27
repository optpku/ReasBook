/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Main
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

attribute [local instance] Units.mulDistribMulActionRight
def delta (σ : G) : Eˣ →* Eˣ where
  toFun x := (σ • x)/x
  map_one' := by simp
  map_mul' x y := by rw [smul_mul'];exact mul_div_mul_comm ..

def prodNorm (G : Type) [CommGroup G] [Fintype G] [MulSemiringAction G E] : Eˣ →* Eˣ where
  toFun x := ∏ g : G, g • x
  map_one' := by simp
  map_mul' x y := by simp [smul_mul',Finset.prod_mul_distrib]

variable (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
def inc : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom

lemma inc_inj : Function.Injective (inc (E := E) F) :=
  fun _ _ h => Units.ext ((algebraMap F E).injective (congrArg Units.val h))

set_option maxHeartbeats 1200000 in
include F in
lemma fixed (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) :
    (inc (E := E) F).range = (delta σ).ker := by
  ext x
  change (∃ a, inc F a = x) ↔ (σ • x) / x = 1
  rw [div_eq_one]
  constructor
  · rintro ⟨a,rfl⟩
    exact Units.ext ((IsGaloisGroup.mulEquivAlgEquiv G F E σ).commutes a)
  · intro hx
    have h (g : G) : g • (x:E) = (x:E) := by
      obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ g)
      exact congrArg Units.val (show σ^k • x = x from
        MulAction.mem_fixedBy_zpow (g := σ) (a := x) hx k)
    obtain ⟨a,ha⟩ := IsGaloisGroup.isInvariant.isInvariant (A := F) (x:E) h
    exact ⟨Units.mk0 a (fun he => x.ne_zero (ha.symm.trans (by rw [he,map_zero]))),Units.ext ha⟩

include G in
lemma norm_inc [FiniteDimensional F E] :
    (inc F).comp (Units.map (Algebra.norm F) : Eˣ →* Fˣ) = prodNorm G := by
  classical
  letI := IsGaloisGroup.isGalois G F E
  let e := IsGaloisGroup.mulEquivAlgEquiv G F E
  ext x
  change algebraMap F E (Algebra.norm F (x:E)) = ((∏ g : G,g • x : Eˣ):E)
  rw [Algebra.norm_eq_prod_automorphisms,← Units.coeHom_apply (∏ g : G,g • x), map_prod]
  exact (Equiv.prod_comp e.toEquiv (fun g => g (x:E))).symm

end NFLocal
