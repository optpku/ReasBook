/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Tactic

@[expose] public section

noncomputable section

universe u

namespace Rep.FiniteCyclicGroup

def coordinateShift (d : ℕ) [NeZero d] (x : ZMod d) : ZMod d :=
  x + 1

/-- The `k`-th iterate of the coordinate step: `coordinateStep d k x = x + k`. It is the power law
of the coordinate cycle, and `coordinateStep d d = 1`, so the cycle has order dividing `d`. -/
def coordinateStep (d : ℕ) [NeZero d] (k : ℕ) (x : ZMod d) : ZMod d :=
  x + k

/-- The `k`-th iterate of the coordinate step adds `k` to the coordinate: the law underlying the
computation of the norm map `N_A = 1 + σ + ⋯ + σⁿ⁻¹` on the permuted coordinates. -/
theorem coordinateStep_apply (d : ℕ) [NeZero d] (k : ℕ) (x : ZMod d) :
    coordinateStep d k x = x + k := rfl

def coordinateShiftPerm (d : ℕ) [NeZero d] : Equiv.Perm (ZMod d) where
  toFun := coordinateShift d
  invFun x := x - 1
  left_inv x := by simp [coordinateShift]
  right_inv x := by simp [coordinateShift]

@[reducible] def coordinateAction (G : Type u) [Group G] (d : ℕ) [NeZero d] (θ : G → ZMod d)
    (h1 : θ 1 = 0) (hmul : ∀ h h', θ (h * h') = θ h' + θ h) : MulAction G (ZMod d) where
  smul h x := x + θ h
  one_smul x := by
    change x + θ 1 = x
    rw [h1, add_zero]
  mul_smul h h' x := by
    change x + θ (h * h') = (x + θ h') + θ h
    rw [hmul, add_assoc]

@[reducible] def permuteCoordinatesDistribMulAction (B : Type u) [AddCommGroup B] {G : Type u}
    [Group G] (d : ℕ) [NeZero d] (θ : G → ZMod d) (h1 : θ 1 = 0)
    (hmul : ∀ h h', θ (h * h') = θ h' + θ h) : DistribMulAction G (ZMod d →₀ B) :=
  haveI : MulAction G (ZMod d) := coordinateAction G d θ h1 hmul
  Finsupp.comapDistribMulAction (G := G) (α := ZMod d) (M := B)

/-- The `G`-action of `permuteCoordinatesDistribMulAction` unfolds to the coordinate permutation
`i ↦ i + θ h`, under `G` acting on `ZMod d` through its (unique) additive action. -/
theorem permuteCoordinates_smul_def {B : Type u} [AddCommGroup B] {G : Type u} [Group G]
    (d : ℕ) [NeZero d] (θ : G → ZMod d) (h1 : θ 1 = 0)
    (hmul : ∀ h h', θ (h * h') = θ h' + θ h) (h : G) (f : ZMod d →₀ B) :
    (haveI : DistribMulAction G (ZMod d →₀ B) :=
        permuteCoordinatesDistribMulAction B d θ h1 hmul
     h • f) = Finsupp.mapDomain (fun i => i + θ h) f := by
  haveI : MulAction G (ZMod d) := coordinateAction G d θ h1 hmul
  have key : ∀ a : ZMod d, (coordinateAction G d θ h1 hmul).smul h a = a + θ h := fun a => rfl
  apply Finsupp.sum_congr
  intro a _
  exact congrArg (fun x => Finsupp.single x (f a)) (key a)

noncomputable def permuteCoordinatesRep (B : Type u) [AddCommGroup B] {G : Type u} [Group G]
    (d : ℕ) [NeZero d] (θ : G → ZMod d) (h1 : θ 1 = 0)
    (hmul : ∀ h h', θ (h * h') = θ h' + θ h) : Rep ℤ G :=
  haveI : DistribMulAction G (ZMod d →₀ B) :=
    permuteCoordinatesDistribMulAction B d θ h1 hmul
  Rep.ofDistribMulAction ℤ G (ZMod d →₀ B)

/-- Unfolding of `permuteCoordinatesRep`: under the `G`-action, an element `h : G` moves a finitely
supported family `f : ZMod d →₀ B` by `Finsupp.mapDomain` along the coordinate permutation
`i ↦ i + θ h`. -/
theorem permuteCoordinatesRep_ρ_apply_apply (B : Type u) [AddCommGroup B] {G : Type u} [Group G]
    (d : ℕ) [NeZero d] (θ : G → ZMod d) (h1 : θ 1 = 0)
    (hmul : ∀ h h', θ (h * h') = θ h' + θ h) (h : G) (f : ZMod d →₀ B) :
    (permuteCoordinatesRep B d θ h1 hmul).ρ h f =
      (haveI : DistribMulAction G (ZMod d →₀ B) :=
          permuteCoordinatesDistribMulAction B d θ h1 hmul
       h • f) :=
  rfl

theorem permuteCoordinatesRep_single {B : Type u} [AddCommGroup B] {G : Type u} [Group G]
    (d : ℕ) [NeZero d] (θ : G → ZMod d) (h1 : θ 1 = 0)
    (hmul : ∀ h h', θ (h * h') = θ h' + θ h) (g : G) (hg : θ g = 1)
    (x : ZMod d) (b : B) :
    (permuteCoordinatesRep B d θ h1 hmul).ρ g (Finsupp.single x b) =
      Finsupp.single (coordinateShift d x) b := by
  rw [permuteCoordinatesRep_ρ_apply_apply, permuteCoordinates_smul_def]
  change Finsupp.mapDomain (fun i => i + θ g) (Finsupp.single x b) =
    Finsupp.single (x + 1) b
  rw [hg]
  simp

noncomputable def permuteCoordinatesRepULift (B : Type u) [AddCommGroup B] {G : Type u} [Group G]
    (d : ℕ) [NeZero d] (θ : G → ZMod d) (h1 : θ 1 = 0)
    (hmul : ∀ h h', θ (h * h') = θ h' + θ h) : Rep (ULift.{u} ℤ) G :=
  -- Local instance justification (noncanonical choice): the scalar action of the lifted copy
  -- `ULift.{u} ℤ` on `B` is the canonical instance of `Mathlib.Algebra.Module.ULift`, kept local
  -- so it does not compete with the ordinary `ℤ`-module structure searched for elsewhere.
  letI : DistribMulAction G (ZMod d →₀ B) :=
    permuteCoordinatesDistribMulAction B d θ h1 hmul
  -- Local instance justification (noncanonical choice): commuting the coordinate permutation of
  -- `G` with the lifted scalars `ULift.{u} ℤ`; both act additively on the coefficients.
  letI : SMulCommClass G (ULift.{u} ℤ) (ZMod d →₀ B) :=
    ⟨fun _ ρ f => Finsupp.mapDomain_smul ρ f⟩
  Rep.ofDistribMulAction (ULift.{u} ℤ) G (ZMod d →₀ B)

/-- The quotient map of the cyclic group generated by `g` onto the cyclic coordinate group. -/
def generatorExponent {G : Type u} [Group G] {d : ℕ} {g : G}
    (hgen : ∀ h, h ∈ Subgroup.zpowers g) (hd : d ∣ orderOf g) :
    G →* Multiplicative (ZMod d) :=
  monoidHomOfForallMemZpowers (g' := Multiplicative.ofAdd (1 : ZMod d)) hgen
    (by
      change addOrderOf (1 : ZMod d) ∣ orderOf g
      rw [ZMod.addOrderOf_one]
      exact hd)

theorem generatorExponent_apply_gen {G : Type u} [Group G] {d : ℕ} {g : G}
    (hgen : ∀ h, h ∈ Subgroup.zpowers g) (hd : d ∣ orderOf g) :
    generatorExponent hgen hd g = Multiplicative.ofAdd (1 : ZMod d) :=
  monoidHomOfForallMemZpowers_apply_gen _ _

/-- The book's coordinate module. The generator sends the old coordinate `i` to `i - 1`,
so the new entry at position `i` is the old entry at position `i + 1`. -/
def coordinateCycleRep (B : Type u) [AddCommGroup B] {G : Type u} [Group G]
    {d : ℕ} [NeZero d] {g : G} (hgen : ∀ h, h ∈ Subgroup.zpowers g) (hd : d ∣ orderOf g) :
    Rep (ULift.{u} ℤ) G :=
  let exp := generatorExponent hgen hd
  permuteCoordinatesRepULift B d (fun h ↦ -(exp h).toAdd) (by
    rw [map_one]
    exact neg_zero) (by
    intro h h'
    rw [map_mul]
    change -((exp h).toAdd + (exp h').toAdd) = -(exp h').toAdd + -(exp h).toAdd
    rw [neg_add_rev])

/-- On the displayed tuple the generator gives `(b₂, …, b_d, b₁)`. -/
theorem coordinateCycleRep_generator (B : Type u) [AddCommGroup B] {G : Type u} [Group G]
    {d : ℕ} [NeZero d] {g : G} (hgen : ∀ h, h ∈ Subgroup.zpowers g) (hd : d ∣ orderOf g)
    (f : ZMod d →₀ B) (i : ZMod d) :
    (show ZMod d →₀ B from (coordinateCycleRep B hgen hd).ρ g f) i = f (i + 1) := by
  classical
  have hs : Function.Injective (fun a : ZMod d => a - 1) := by
    intro a b hab
    simpa using congrArg (fun z : ZMod d => z + 1) hab
  have h := Finsupp.mapDomain_apply hs f (i + 1)
  change Finsupp.mapDomain (fun a : ZMod d => a - 1) f (i + 1 - 1) = f (i + 1) at h
  rw [add_sub_cancel_right] at h
  change Finsupp.mapDomain (fun a : ZMod d => a + -(generatorExponent hgen hd g).toAdd) f i = _
  rw [generatorExponent_apply_gen]
  change Finsupp.mapDomain (fun a : ZMod d => a + -(1 : ZMod d)) f i = _
  simpa only [sub_eq_add_neg] using h

def smulRange (B : Type u) [AddCommGroup B] (m : ℕ) : AddSubgroup B :=
  AddSubgroup.map (AddMonoidHom.mk' (fun b : B => m • b) (fun x y => smul_add m x y)) ⊤

abbrev quotientBySmul (B : Type u) [AddCommGroup B] (m : ℕ) : Type u :=
  B ⧸ smulRange B m

/-- The subgroup `mB = smulRange B m` consists exactly of the multiples `m • b` of `m` in `B`. -/
theorem mem_smulRange_iff (B : Type u) [AddCommGroup B] (m : ℕ) (x : B) :
    x ∈ smulRange B m ↔ ∃ b : B, m • b = x := by
  constructor
  · rintro ⟨b, _, hb⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, AddSubgroup.mem_top b, hb⟩

end Rep.FiniteCyclicGroup
