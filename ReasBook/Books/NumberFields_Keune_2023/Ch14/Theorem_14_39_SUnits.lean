/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Valuations
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Lattice

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
namespace NumberField.NFHasse
open NFGlobal
set_option backward.isDefEq.respectTransparency false

variable {L : Type u} [Field L] [NumberField L]
variable (t : Finset (HeightOneSpectrum (𝓞 L)))

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma ordinary (x : Lˣ) :
    (∀ p, ord p x = 1) ↔ ∃ u : (𝓞 L)ˣ, Units.map (algebraMap (𝓞 L) L).toMonoidHom u = x := by
  have he : (∀ p, ord p x = 1) ↔ toPrincipalIdeal (𝓞 L) L x = 1 := by
    constructor
    · intro h
      apply NFSup.count_ext
      intro q
      rw [Units.val_one,count_one]
      exact congrArg Multiplicative.toAdd (h q)
    · intro h p
      apply Multiplicative.toAdd.injective
      change count L p (toPrincipalIdeal (𝓞 L) L x) = 0
      rw [h,Units.val_one,count_one]
  rw [he,toPrincipalIdeal_eq_iff,Units.val_one,eq_comm,← spanSingleton_one,spanSingleton_eq_spanSingleton]
  apply exists_congr
  intro u
  change (u.val • (1 : L) = x.val) ↔ _
  rw [Algebra.smul_def,mul_one,Units.ext_iff]
  rfl

def regular : Additive (𝓞 L)ˣ →+ Additive (divisor t).ker :=
  ((Units.map (algebraMap (𝓞 L) L).toMonoidHom).codRestrict (divisor t).ker
    (fun a => (unit_criterion t _).mpr fun p _ => (ordinary _).mpr ⟨a,rfl⟩ p)).toAdditive

def valuation_vector : Additive (divisor t).ker →+ (t → ℤ) where
  toFun x q := (ord q.val x.toMul.val).toAdd
  map_zero' := by funext q;change (ord q.val 1).toAdd = 0;rw [map_one];rfl
  map_add' := by
    intro a b
    funext q
    change (ord q.val (a.toMul.val * b.toMul.val)).toAdd = _
    rw [map_mul]
    rfl

lemma regular_inj : Function.Injective (regular t) := by
  intro a b h
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun z : Additive (divisor t).ker => (z.toMul.val : L)) h

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma regular_exact : (regular t).range = (valuation_vector t).ker := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    change valuation_vector t (regular t b) = 0
    funext p
    exact congrArg Multiplicative.toAdd
      ((ordinary (regular t b).toMul.val).mpr ⟨b.toMul,rfl⟩ p.val)
  · intro ha
    have h (p) : ord p a.toMul.val = 1 := by
      by_cases hp : p ∈ t
      · exact Multiplicative.toAdd.injective (congrFun (show valuation_vector t a = 0 from ha) ⟨p,hp⟩)
      exact (unit_criterion _ _).mp a.toMul.property p hp
    obtain ⟨b,hb⟩ := (ordinary _).mp h
    exact ⟨Additive.ofMul b,Additive.toMul.injective (Subtype.ext hb)⟩

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma lift_prime (n : ℕ) (hn : (toPrincipalIdeal (𝓞 L) L).range.index = n) (p : t) :
    ∃ x : Additive (divisor t).ker, valuation_vector t x = n • Pi.single p (1:ℤ) := by
  let I := primeIdealUnit L p.val
  have hI : I ^ n ∈ (toPrincipalIdeal (𝓞 L) L).range := by
    rw [← hn]
    exact Subgroup.pow_index_mem _ _
  obtain ⟨a,ha⟩ := hI
  have he (q) : (ord q a).toAdd = (n:ℤ) * (if p.val = q then 1 else 0) := by
    change count L q (toPrincipalIdeal (𝓞 L) L a) = _
    rw [ha,Units.val_pow_eq_pow_val,count_pow]
    unfold I
    rw [coe_primeIdealUnit_count,count_maximal]
  have ht : a ∈ (divisor t).ker := by
    apply (unit_criterion t _).mpr
    intro q hq
    apply Multiplicative.toAdd.injective
    rw [he,if_neg (show p.val ≠ q from fun h => hq (h ▸ p.property)),mul_zero]
    rfl
  refine ⟨Additive.ofMul ⟨a,ht⟩,?_⟩
  ext q
  change (ord q.val a).toAdd = _
  rw [he,Pi.smul_apply,Int.nsmul_eq_mul,Pi.single_apply]
  simp [eq_comm]

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma lift_coordinates :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ y : (t → ℤ) →+ Additive (divisor t).ker,
      ∀ f, valuation_vector t (y f) = n • f := by
  let H := (toPrincipalIdeal (𝓞 L) L).range
  let n := H.index
  have hn : n ≠ 0 := by
    letI : Finite ((FractionalIdeal (𝓞 L)⁰ L)ˣ ⧸ H) :=
      Finite.of_surjective _ (ClassGroup.equiv (R := 𝓞 L) L).surjective
    exact Subgroup.index_ne_zero_of_finite
  choose a ha using lift_prime t n rfl
  let y := (AddMonoidHom.fst _ _).comp (lattice a)
  refine ⟨n,hn,y,?_⟩
  intro f
  change valuation_vector t (∑ p, f p • a p) = _
  rw [map_sum]
  simp_rw [map_zsmul,ha,smul_comm (f _) n]
  rw [← Finset.smul_sum]
  exact congrArg (fun x : t → ℤ => n • x) (push_single (AddMonoidHom.id _) f).symm

end NumberField.NFHasse
