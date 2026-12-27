/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi

/-! # Theorem 18.34 · Keune, *Number Fields* -/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section

namespace NormRelation

variable {I G R A : Type*}
variable [Fintype I] [CommGroup G] [Fintype G]
variable [CommRing R] [AddCommGroup A] [Module R A]

abbrev ZGA (G : Type*) [CommGroup G] := MonoidAlgebra ℤ G

open scoped Classical in
def degree (U : I → Subgroup G) (i : I) : ℕ :=
  Fintype.card (U i)

open scoped Classical in
def normElt (U : I → Subgroup G) (i : I) : ZGA G :=
  ∑ g : U i, MonoidAlgebra.of ℤ G (g : G)

def complementary (U : I → Subgroup G) (i : I) : ZGA G :=
  (degree U i : ZGA G) - normElt U i

open scoped Classical in
def atom (U : I → Subgroup G) (s : Finset I) : ZGA G :=
  (∏ i ∈ s, normElt U i) *
    ∏ i ∈ (Finset.univ \ s), complementary U i

def denominator (U : I → Subgroup G) : ℕ :=
  ∏ i, degree U i

def IsNormRelation (U : I → Subgroup G) (k l : I → ℕ) : Prop :=
  (∑ i, ((k i : ℤ) - (l i : ℤ)) • normElt U i) = 0

open scoped Classical in
lemma subgroup_mul_norm (U : I → Subgroup G) (i : I)
    (g : U i) :
    MonoidAlgebra.of ℤ G (g : G) * normElt U i = normElt U i := by
  classical
  unfold normElt
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro h
  change MonoidAlgebra.of ℤ G (g : G) *
      MonoidAlgebra.of ℤ G (h : G) =
    MonoidAlgebra.of ℤ G ((g : G) * (h : G))
  rw [map_mul]

open scoped Classical in
lemma norm_sq (U : I → Subgroup G) (i : I) :
    normElt U i * normElt U i =
      (degree U i : ZGA G) * normElt U i := by
  classical
  calc
    normElt U i * normElt U i =
        ∑ g : U i, MonoidAlgebra.of ℤ G (g : G) * normElt U i := by
          rw [← Finset.sum_mul]
          rfl
    _ = ∑ _g : U i, normElt U i := by
          apply Finset.sum_congr rfl
          intro g _
          exact subgroup_mul_norm U i g
    _ = (degree U i : ZGA G) * normElt U i := by
          simp [degree, nsmul_eq_mul]

lemma norm_complementary (U : I → Subgroup G) (i : I) :
    normElt U i * complementary U i = 0 := by
  unfold complementary
  rw [mul_sub, norm_sq, mul_comm (normElt U i), sub_self]

open scoped Classical in
lemma norm_dvd_atom (U : I → Subgroup G) (s : Finset I)
    (i : I) (hi : i ∈ s) :
    normElt U i ∣ atom U s := by
  unfold atom
  exact dvd_mul_of_dvd_left
    (Finset.dvd_prod_of_mem (normElt U) hi) _

open scoped Classical in
lemma complementary_dvd_atom (U : I → Subgroup G) (s : Finset I)
    (i : I) (hi : i ∉ s) :
    complementary U i ∣ atom U s := by
  unfold atom
  apply dvd_mul_of_dvd_right
  exact Finset.dvd_prod_of_mem (complementary U)
    (by simp [hi])

lemma subgroup_mul_atom (U : I → Subgroup G) (s : Finset I)
    (i : I) (hi : i ∈ s) (g : U i) :
    MonoidAlgebra.of ℤ G (g : G) * atom U s = atom U s := by
  obtain ⟨b, hb⟩ := norm_dvd_atom U s i hi
  rw [hb, ← mul_assoc, subgroup_mul_norm]

open scoped Classical in
lemma norm_mul_atom (U : I → Subgroup G) (s : Finset I) (i : I) :
    normElt U i * atom U s =
      if i ∈ s then (degree U i) • atom U s else 0 := by
  classical
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    obtain ⟨b, hb⟩ := norm_dvd_atom U s i hi
    rw [hb, ← mul_assoc, norm_sq, mul_assoc, nsmul_eq_mul]
  · rw [if_neg hi]
    obtain ⟨b, hb⟩ := complementary_dvd_atom U s i hi
    rw [hb, ← mul_assoc, norm_complementary, zero_mul]

lemma atom_mul_eq_zero_of_mem_notMem
    (U : I → Subgroup G) (s t : Finset I)
    (i : I) (hs : i ∈ s) (ht : i ∉ t) :
    atom U s * atom U t = 0 := by
  obtain ⟨a, ha⟩ := norm_dvd_atom U s i hs
  obtain ⟨b, hb⟩ := complementary_dvd_atom U t i ht
  rw [ha, hb]
  calc
    normElt U i * a * (complementary U i * b) =
        (normElt U i * complementary U i) * (a * b) := by ring
    _ = 0 := by rw [norm_complementary, zero_mul]

open scoped Classical in
lemma atom_orthogonal (U : I → Subgroup G) (s t : Finset I)
    (hst : s ≠ t) :
    atom U s * atom U t = 0 := by
  classical
  by_cases h : s ⊆ t
  · have h' : ¬ t ⊆ s := fun hts => hst (Finset.Subset.antisymm h hts)
    obtain ⟨i, hit, his⟩ := Finset.not_subset.mp h'
    rw [mul_comm]
    exact atom_mul_eq_zero_of_mem_notMem U t s i hit his
  · obtain ⟨i, his, hit⟩ := Finset.not_subset.mp h
    exact atom_mul_eq_zero_of_mem_notMem U s t i his hit

open scoped Classical in
lemma sum_atom (U : I → Subgroup G) :
    (∑ s : Finset I, atom U s) = (denominator U : ZGA G) := by
  classical
  have hp : (Finset.univ : Finset I).powerset =
      (Finset.univ : Finset (Finset I)) := by
    ext s
    simp
  calc
    (∑ s : Finset I, atom U s) =
        ∏ i, (normElt U i + complementary U i) := by
          rw [Finset.prod_add, hp]
          rfl
    _ = ∏ i, (degree U i : ZGA G) := by
          apply Finset.prod_congr rfl
          intro i _
          unfold complementary
          abel
    _ = (denominator U : ZGA G) := by
          simp [denominator]

-- A coefficientwise proof avoids any assumption that ℤ[G]
-- is an integral domain.  In general it is not a domain.
lemma int_smul_eq_zero_of_ne_zero
    (z : ℤ) (c : ZGA G) (hc : c ≠ 0)
    (h : z • c = 0) : z = 0 := by
  by_contra hz
  apply hc
  ext g
  have hg := congrArg (fun a : ZGA G => a.coeff g) h
  have hmul : z * c.coeff g = 0 := by
    rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_zero] at hg
    change z * c.coeff g = 0 at hg
    exact hg
  simpa using (mul_eq_zero.mp hmul).resolve_left hz

open scoped Classical in
lemma atom_integer_relation
    (U : I → Subgroup G) (k l : I → ℕ)
    (hrel : IsNormRelation U k l) (s : Finset I) :
    (∑ i ∈ s, ((k i : ℤ) - (l i : ℤ)) * (degree U i : ℤ)) •
      atom U s = 0 := by
  classical
  have h := congrArg (fun a : ZGA G => a * atom U s) hrel
  change (∑ i, ((k i : ℤ) - (l i : ℤ)) • normElt U i) *
      atom U s = 0 * atom U s at h
  rw [zero_mul, Finset.sum_mul] at h
  simp only [smul_mul_assoc, norm_mul_atom] at h
  have hterm (i : I) :
      ((k i : ℤ) - (l i : ℤ)) •
          (if i ∈ s then degree U i • atom U s else 0) =
        if i ∈ s then
          (((k i : ℤ) - (l i : ℤ)) * (degree U i : ℤ)) • atom U s
        else 0 := by
    by_cases hi : i ∈ s
    · rw [if_pos hi, if_pos hi]
      rw [← Nat.cast_smul_eq_nsmul ℤ, mul_smul]
    · simp [hi]
  simp_rw [hterm] at h
  rw [← Finset.sum_filter] at h
  have hf : Finset.univ.filter (fun i : I => i ∈ s) = s := by
    ext i
    simp
  rw [hf, ← Finset.sum_smul] at h
  exact h

lemma atom_multiplicity
    (U : I → Subgroup G) (k l : I → ℕ)
    (hrel : IsNormRelation U k l) (s : Finset I)
    (hs : atom U s ≠ 0) :
    (∑ i ∈ s, k i * degree U i) =
      ∑ i ∈ s, l i * degree U i := by
  have hz := int_smul_eq_zero_of_ne_zero _ (atom U s) hs
    (atom_integer_relation U k l hrel s)
  have he : (∑ i ∈ s, (k i : ℤ) * (degree U i : ℤ)) =
      ∑ i ∈ s, (l i : ℤ) * (degree U i : ℤ) := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa only [sub_mul] using hz
  exact_mod_cast he

open scoped Classical in
lemma degree_dvd_group_card (U : I → Subgroup G) (i : I) :
    degree U i ∣ Fintype.card G := by
  simpa [degree, Nat.card_eq_fintype_card] using
    (U i).card_subgroup_dvd_card

lemma degree_isUnit (U : I → Subgroup G)
    (hG : IsUnit (Fintype.card G : R)) (i : I) :
    IsUnit (degree U i : R) := by
  obtain ⟨m, hm⟩ := degree_dvd_group_card U i
  have hd : (degree U i : R) ∣ (Fintype.card G : R) := by
    refine ⟨(m : R), ?_⟩
    simpa only [Nat.cast_mul] using congrArg (fun a : ℕ => (a : R)) hm
  exact isUnit_of_dvd_unit hd hG

open scoped Classical in
lemma denominator_isUnit (U : I → Subgroup G)
    (hG : IsUnit (Fintype.card G : R)) :
    IsUnit (denominator U : R) := by
  classical
  have aux (s : Finset I) :
      IsUnit (∏ i ∈ s, (degree U i : R)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (degree_isUnit U hG i).mul ih
  simpa [denominator] using aux Finset.univ

abbrev fixedSubmodule (ρ : Representation R G A) (H : Subgroup G) :
    Submodule R A := Representation.invariants (ρ.comp H.subtype)

@[simp] lemma mem_fixedSubmodule
    (ρ : Representation R G A) (H : Subgroup G) (x : A) :
    x ∈ fixedSubmodule ρ H ↔ ∀ g : H, ρ (g : G) x = x :=
  Iff.rfl

-- The target algebra need not be commutative.
-- Its ℤ-algebra structure is canonical.

def integralAction (ρ : Representation R G A) :
    ZGA G →ₐ[ℤ] Module.End R A :=
  MonoidAlgebra.lift ℤ (Module.End R A) G ρ

@[simp] lemma integralAction_of (ρ : Representation R G A) (g : G) :
    integralAction ρ (MonoidAlgebra.of ℤ G g) = ρ g := by
  simp [integralAction]

lemma integralAction_natCast (ρ : Representation R G A)
    (n : ℕ) (x : A) :
    integralAction ρ (n : ZGA G) x = n • x := by
  rw [← nsmul_one, map_nsmul, map_one]
  rw [LinearMap.smul_apply]
  rfl

open scoped Classical in
lemma norm_apply_fixed (ρ : Representation R G A)
    (U : I → Subgroup G) (i : I) (x : A)
    (hx : x ∈ fixedSubmodule ρ (U i)) :
    integralAction ρ (normElt U i) x = degree U i • x := by
  classical
  unfold normElt
  rw [map_sum, LinearMap.sum_apply]
  calc
    (∑ g : U i, integralAction ρ
        (MonoidAlgebra.of ℤ G (g : G)) x) =
        ∑ _g : U i, x := by
          apply Finset.sum_congr rfl
          intro g _
          rw [integralAction_of]
          exact hx g
    _ = degree U i • x := by simp [degree]

lemma complementary_apply_fixed (ρ : Representation R G A)
    (U : I → Subgroup G) (i : I) (x : A)
    (hx : x ∈ fixedSubmodule ρ (U i)) :
    integralAction ρ (complementary U i) x = 0 := by
  unfold complementary
  rw [map_sub, LinearMap.sub_apply, integralAction_natCast,
    norm_apply_fixed ρ U i x hx, sub_self]

open scoped Classical in
structure CommonProjections (X : I → Submodule R A) where
  P : Finset I → Module.End R A
  total : ∀ x : A, (∑ s, P s x) = x
  orthogonal : ∀ s t, s ≠ t → ∀ x : A, P s (P t x) = 0
  range_le : ∀ s i, i ∈ s → ∀ x : A, P s x ∈ X i
  annihilate : ∀ s i, i ∉ s → ∀ x : A, x ∈ X i → P s x = 0

variable {X : I → Submodule R A}

namespace CommonProjections

variable (Q : CommonProjections X)

abbrev block (s : Finset I) : Submodule R A :=
  LinearMap.range (Q.P s)

lemma idempotent (s : Finset I) (x : A) :
    Q.P s (Q.P s x) = Q.P s x := by
  have h := congrArg (fun y : A => Q.P s y) (Q.total x)
  rw [map_sum] at h
  rw [Finset.sum_eq_single s] at h
  · exact h
  · intro t _ ht
    exact Q.orthogonal s t (Ne.symm ht) x
  · simp

lemma apply_block_self (s : Finset I) (x : Q.block s) :
    Q.P s (x : A) = (x : A) := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact Q.idempotent s y

lemma apply_block_ne (s t : Finset I) (hst : s ≠ t)
    (x : Q.block t) : Q.P s (x : A) = 0 := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact Q.orthogonal s t hst y

lemma block_le (s : Finset I) (i : I) (hi : i ∈ s) :
    Q.block s ≤ X i := by
  rintro x ⟨y, rfl⟩
  exact Q.range_le s i hi y

end CommonProjections

def normalizedAtom (ρ : Representation R G A)
    (U : I → Subgroup G) (u : Rˣ) (s : Finset I) :
    Module.End R A :=
  (↑(u⁻¹) : R) • integralAction ρ (atom U s)

lemma normalizedAtom_total (ρ : Representation R G A)
    (U : I → Subgroup G) (u : Rˣ)
    (hu : (u : R) = (denominator U : R)) (x : A) :
    (∑ s : Finset I, normalizedAtom ρ U u s x) = x := by
  unfold normalizedAtom
  simp only [LinearMap.smul_apply]
  rw [← Finset.smul_sum, ← LinearMap.sum_apply, ← map_sum,
    sum_atom, integralAction_natCast]
  rw [← Nat.cast_smul_eq_nsmul R, ← hu, smul_smul]
  simp

lemma normalizedAtom_orthogonal (ρ : Representation R G A)
    (U : I → Subgroup G) (u : Rˣ)
    (s t : Finset I) (hst : s ≠ t) (x : A) :
    normalizedAtom ρ U u s (normalizedAtom ρ U u t x) = 0 := by
  have h : integralAction ρ (atom U s)
      (integralAction ρ (atom U t) x) = 0 := by
    change (integralAction ρ (atom U s) *
      integralAction ρ (atom U t)) x = 0
    rw [← map_mul, atom_orthogonal U s t hst, map_zero]
    rfl
  simp only [normalizedAtom, LinearMap.smul_apply, map_smul,
    h, smul_zero]

lemma normalizedAtom_range_le (ρ : Representation R G A)
    (U : I → Subgroup G) (u : Rˣ)
    (s : Finset I) (i : I) (hi : i ∈ s) (x : A) :
    normalizedAtom ρ U u s x ∈ fixedSubmodule ρ (U i) := by
  intro g
  have h : ρ (g : G) (integralAction ρ (atom U s) x) =
      integralAction ρ (atom U s) x := by
    rw [← integralAction_of ρ (g : G)]
    change (integralAction ρ (MonoidAlgebra.of ℤ G (g : G)) *
      integralAction ρ (atom U s)) x = _
    rw [← map_mul, subgroup_mul_atom U s i hi g]
  change ρ (g : G) (normalizedAtom ρ U u s x) = normalizedAtom ρ U u s x
  simp only [normalizedAtom, LinearMap.smul_apply, map_smul, h]

lemma normalizedAtom_annihilate (ρ : Representation R G A)
    (U : I → Subgroup G) (u : Rˣ)
    (s : Finset I) (i : I) (hi : i ∉ s)
    (x : A) (hx : x ∈ fixedSubmodule ρ (U i)) :
    normalizedAtom ρ U u s x = 0 := by
  obtain ⟨b, hb⟩ := complementary_dvd_atom U s i hi
  unfold normalizedAtom
  rw [LinearMap.smul_apply, hb, mul_comm (complementary U i), map_mul]
  change (↑(u⁻¹) : R) •
    (integralAction ρ b (integralAction ρ (complementary U i) x)) = 0
  rw [complementary_apply_fixed ρ U i x hx, map_zero, smul_zero]

def normProjections (ρ : Representation R G A)
    (U : I → Subgroup G) (u : Rˣ)
    (hu : (u : R) = (denominator U : R)) :
    CommonProjections (fun i => fixedSubmodule ρ (U i)) where
  P := normalizedAtom ρ U u
  total := normalizedAtom_total ρ U u hu
  orthogonal := normalizedAtom_orthogonal ρ U u
  range_le := normalizedAtom_range_le ρ U u
  annihilate := normalizedAtom_annihilate ρ U u

-- m i is the desired number of copies of X i.
-- An S-slot consists of an i belonging to S and a coordinate
-- belonging to Fin (m i).

abbrev Slot (m : I → ℕ) (s : Finset I) :=
  Σ i : ↥s, Fin (m i.val)

lemma card_slot (m : I → ℕ) (s : Finset I) :
    Fintype.card (Slot m s) = ∑ i ∈ s, m i := by
  classical
  unfold Slot
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa using (Finset.sum_attach s m)

abbrev Copies (X : I → Submodule R A) (m : I → ℕ) :=
  ∀ i, Fin (m i) → X i

namespace CommonProjections

variable (Q : CommonProjections X)

abbrev Blocks (m : I → ℕ) :=
  ∀ s : Finset I, Slot m s → Q.block s

-- Project each original coordinate into every compatible atom.

def analyse (m : I → ℕ) : Copies X m →ₗ[R] Q.Blocks m where
  toFun x := fun s j =>
    ⟨Q.P s (x j.1.val j.2 : A),
      ⟨(x j.1.val j.2 : A), rfl⟩⟩
  map_add' := by
    intro x y
    funext s j
    apply Subtype.ext
    simp
  map_smul' := by
    intro r x
    funext s j
    apply Subtype.ext
    simp

-- Extract a compatible block coordinate, or zero if i is absent.

open scoped Classical in
def component (m : I → ℕ) (y : Q.Blocks m)
    (i : I) (j : Fin (m i)) (s : Finset I) : X i :=
  if h : i ∈ s then
    ⟨(y s ⟨⟨i, h⟩, j⟩ : A),
      Q.block_le s i h (y s ⟨⟨i, h⟩, j⟩).property⟩
  else 0

-- The inverse is addition of the compatible components.

def synthesize (m : I → ℕ) (y : Q.Blocks m) : Copies X m :=
  fun i j => ∑ s, Q.component m y i j s

open scoped Classical in
lemma component_analyse (m : I → ℕ) (x : Copies X m)
    (i : I) (j : Fin (m i)) (s : Finset I) :
    (Q.component m (Q.analyse m x) i j s : A) =
      Q.P s (x i j : A) := by
  classical
  by_cases h : i ∈ s
  · simp [component, h, analyse]
  · simp only [component, dif_neg h, Submodule.coe_zero]
    exact (Q.annihilate s i h _ (x i j).property).symm

lemma synthesize_analyse (m : I → ℕ) (x : Copies X m) :
    Q.synthesize m (Q.analyse m x) = x := by
  classical
  funext i j
  apply Subtype.ext
  change (X i).subtype (∑ s, Q.component m (Q.analyse m x) i j s) = _
  rw [map_sum]
  change (∑ s, (Q.component m (Q.analyse m x) i j s : A)) = _
  simp_rw [Q.component_analyse]
  exact Q.total (x i j : A)

open scoped Classical in
lemma project_component_self (m : I → ℕ) (y : Q.Blocks m)
    (s : Finset I) (i : I) (hi : i ∈ s) (j : Fin (m i)) :
    Q.P s (Q.component m y i j s : A) =
      (y s ⟨⟨i, hi⟩, j⟩ : A) := by
  classical
  simp only [component, dif_pos hi]
  exact Q.apply_block_self s _

open scoped Classical in
lemma project_component_ne (m : I → ℕ) (y : Q.Blocks m)
    (s t : Finset I) (hst : s ≠ t)
    (i : I) (j : Fin (m i)) :
    Q.P s (Q.component m y i j t : A) = 0 := by
  classical
  by_cases hi : i ∈ t
  · simp only [component, dif_pos hi]
    exact Q.apply_block_ne s t hst _
  · simp [component, hi]

lemma analyse_synthesize (m : I → ℕ) (y : Q.Blocks m) :
    Q.analyse m (Q.synthesize m y) = y := by
  classical
  funext s a
  rcases a with ⟨⟨i, hi⟩, j⟩
  apply Subtype.ext
  change Q.P s ((X i).subtype (∑ t, Q.component m y i j t)) =
    (y s ⟨⟨i, hi⟩, j⟩ : A)
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single s]
  · exact Q.project_component_self m y s i hi j
  · intro t _ ht
    exact Q.project_component_ne m y s t (Ne.symm ht) i j
  · simp

-- This is the reusable common-projection decomposition theorem.

def decompose (m : I → ℕ) :
    Copies X m ≃ₗ[R] Q.Blocks m where
  toLinearMap := Q.analyse m
  invFun := Q.synthesize m
  left_inv := Q.synthesize_analyse m
  right_inv := Q.analyse_synthesize m

end CommonProjections

-- Reindex a constant coordinate family along an equivalence of types.
-- Giving this constructor explicitly avoids dependent Pi transports.

def reindex {J K B : Type*}
    [AddCommGroup B] [Module R B] (e : J ≃ K) :
    (J → B) ≃ₗ[R] (K → B) where
  toFun x := fun k => x (e.symm k)
  invFun y := fun j => y (e j)
  left_inv := by
    intro x
    funext j
    simp
  right_inv := by
    intro y
    funext k
    simp
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro r x
    rfl

-- No equivalence of index types is required when the values are zero.

def reindexZero {J K B : Type*}
    [AddCommGroup B] [Module R B] (hB : ∀ b : B, b = 0) :
    (J → B) ≃ₗ[R] (K → B) where
  toFun := fun _ => 0
  invFun := fun _ => 0
  left_inv := by
    intro x
    funext j
    exact (hB (x j)).symm
  right_inv := by
    intro y
    funext k
    exact (hB (y k)).symm
  map_add' := by simp
  map_smul' := by simp

abbrev multiplicity (U : I → Subgroup G) (k : I → ℕ) (i : I) :=
  k i * degree U i

lemma slot_card_eq (U : I → Subgroup G) (k l : I → ℕ)
    (hrel : IsNormRelation U k l) (s : Finset I)
    (hs : atom U s ≠ 0) :
    Fintype.card (Slot (multiplicity U k) s) =
      Fintype.card (Slot (multiplicity U l) s) := by
  rw [card_slot, card_slot]
  exact atom_multiplicity U k l hrel s hs

lemma zero_atom_block (ρ : Representation R G A)
    (U : I → Subgroup G) (u : Rˣ)
    (hu : (u : R) = (denominator U : R))
    (s : Finset I) (hs : atom U s = 0) :
    ∀ b : (normProjections ρ U u hu).block s, b = 0 := by
  intro b
  apply Subtype.ext
  obtain ⟨x, hx⟩ := b.property
  rw [← hx]
  change normalizedAtom ρ U u s x = 0
  simp [normalizedAtom, hs]

open scoped Classical in
noncomputable def blockEquiv (ρ : Representation R G A)
    (U : I → Subgroup G) (k l : I → ℕ)
    (hrel : IsNormRelation U k l)
    (u : Rˣ) (hu : (u : R) = (denominator U : R))
    (s : Finset I) :
    (Slot (multiplicity U k) s → (normProjections ρ U u hu).block s)
      ≃ₗ[R]
    (Slot (multiplicity U l) s → (normProjections ρ U u hu).block s) := by
  classical
  by_cases hs : atom U s = 0
  · exact reindexZero (zero_atom_block ρ U u hu s hs)
  · exact reindex
      (Fintype.equivOfCardEq (slot_card_eq U k l hrel s hs))

open scoped Classical in
noncomputable def normRelationEquiv
    (ρ : Representation R G A)
    (U : I → Subgroup G) (k l : I → ℕ)
    (hG : IsUnit (Fintype.card G : R))
    (hrel : IsNormRelation U k l) :
    (∀ i, Fin (k i * Fintype.card (U i)) → fixedSubmodule ρ (U i))
      ≃ₗ[R]
    (∀ i, Fin (l i * Fintype.card (U i)) → fixedSubmodule ρ (U i)) := by
  classical
  let u : Rˣ := (denominator_isUnit U hG).unit
  have hu : (u : R) = (denominator U : R) :=
    (denominator_isUnit U hG).unit_spec
  let Q := normProjections ρ U u hu
  let E : Q.Blocks (multiplicity U k) ≃ₗ[R]
      Q.Blocks (multiplicity U l) :=
    LinearEquiv.piCongrRight
      (fun s => blockEquiv ρ U k l hrel u hu s)
  exact ((Q.decompose (multiplicity U k)).trans E).trans
    (Q.decompose (multiplicity U l)).symm

end NormRelation

namespace NumberField

/-- For each subgroup U, take k(U) copies of the U-invariants. -/
abbrev invariantMultiplicitySum_18_60
    {G R A : Type*} [Group G] [CommRing R] [AddCommGroup A] [Module R A]
    (ρ : Representation R G A) (k : Subgroup G → ℕ) :=
  DirectSum (Subgroup G) (fun U => Fin (k U) → Representation.invariants (ρ.comp U.subtype))

open scoped Classical in
theorem nonempty_invariantMultiplicitySum_equiv_of_normRelation_18_60
    {G R A : Type*} [Group G] [Fintype G] [IsMulCommutative G]
    [CommRing R] [AddCommGroup A] [Module R A] (hunit : IsUnit (Nat.card G : R))
    (ρ : Representation R G A) (n : Subgroup G →₀ ℤ) (hn : IsNormRelation n)
    (k l : Subgroup G → ℕ) (hkl : ∀ U, n U = (k U : ℤ) - (l U : ℤ)) :
    Nonempty ((invariantMultiplicitySum_18_60 ρ (fun U => k U * Nat.card U)) ≃ₗ[R]
      (invariantMultiplicitySum_18_60 ρ (fun U => l U * Nat.card U))) := by
  classical
  letI : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  let U : Subgroup G → Subgroup G := id
  have hn' : NormRelation.IsNormRelation U k l := by
    change (∑ H : Subgroup G, ((k H : ℤ) - (l H : ℤ)) •
      NormRelation.normElt U H) = 0
    simp_rw [← hkl]
    have hf (H : Subgroup G) : NormRelation.normElt U H = normElement H := rfl
    simp_rw [hf]
    change ∑ H ∈ n.support, n H • normElement H = 0 at hn
    rw [← Finset.sum_subset (Finset.subset_univ n.support) (fun H _ hh => by
      rw [Finsupp.notMem_support_iff.mp hh, zero_smul])]
    exact hn
  have hu : IsUnit (Fintype.card G : R) := by
    simpa [Nat.card_eq_fintype_card] using hunit
  let e := NormRelation.normRelationEquiv ρ U k l hu hn'
  let e' : (∀ H : Subgroup G, Fin (k H * Nat.card H) → Representation.invariants (ρ.comp H.subtype))
      ≃ₗ[R] (∀ H : Subgroup G, Fin (l H * Nat.card H) → Representation.invariants (ρ.comp H.subtype)) := by
    let reindexK := LinearEquiv.piCongrRight (fun H : Subgroup G =>
      NormRelation.reindex (R := R) (B := Representation.invariants (ρ.comp H.subtype))
        (finCongr (congrArg (k H * ·) (Nat.card_eq_fintype_card (α := H)))))
    let reindexL := LinearEquiv.piCongrRight (fun H : Subgroup G =>
      NormRelation.reindex (R := R) (B := Representation.invariants (ρ.comp H.subtype))
        (finCongr (congrArg (l H * ·) (Nat.card_eq_fintype_card (α := H)))))
    exact (reindexK.trans e).trans reindexL.symm
  exact ⟨(DirectSum.linearEquivFunOnFintype R _ _).trans
    (e'.trans (DirectSum.linearEquivFunOnFintype R _ _).symm)⟩

end NumberField
