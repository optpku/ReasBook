/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

@[expose] public section

noncomputable section

namespace Ideal

variable {R K L : Type*} [CommRing R] [Field K] [Field L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

noncomputable def SplitsCompletely (p : Ideal R) (K' : IntermediateField K L) : Prop :=
  ∀ 𝔭 ∈ p.primesOver (integralClosure R K'), 𝔭.ramificationIdx R = 1 ∧ 𝔭.inertiaDeg R = 1

/-- The defining condition of `Ideal.SplitsCompletely`: `p` splits completely in `K'` exactly when
every prime ideal of the integral closure of `R` in `K'` above `p` has ramification index and
inertia degree `1` over `R`. -/
theorem splitsCompletely_def (p : Ideal R) (K' : IntermediateField K L) :
    SplitsCompletely p K' ↔
      ∀ 𝔭 ∈ p.primesOver (integralClosure R K'), 𝔭.ramificationIdx R = 1 ∧ 𝔭.inertiaDeg R = 1 :=
  Iff.rfl

end Ideal

open scoped Pointwise
namespace Ideal
noncomputable section
universe u v w x
variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [FiniteDimensional K L] [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
  [IsIntegralClosure S R L] [MulSemiringAction Gal(L/K) S] [SMulDistribClass Gal(L/K) S L]
theorem intermediateField_integral_coe (F : IntermediateField K L)
    (a : integralClosure R F) : IsIntegral R ((a : F) : L) := by
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  exact IsIntegral.algebraMap (show IsIntegral R (a : F) from a.property)

def closureMap (F : IntermediateField K L) :
    integralClosure R F →ₐ[R] S where
  toFun a := IsIntegralClosure.mk' S ((a : F) : L) (intermediateField_integral_coe F a)
  map_one' := by
    apply IsIntegralClosure.algebraMap_injective S R L
    simp
  map_zero' := by
    apply IsIntegralClosure.algebraMap_injective S R L
    simp
  map_add' a b := by
    apply IsIntegralClosure.algebraMap_injective S R L
    simp [IsIntegralClosure.algebraMap_mk']
  map_mul' a b := by
    apply IsIntegralClosure.algebraMap_injective S R L
    simp [IsIntegralClosure.algebraMap_mk']
  commutes' a := by
    apply IsIntegralClosure.algebraMap_injective S R L
    simp only [IsIntegralClosure.algebraMap_mk', Subalgebra.coe_algebraMap]
    rw [← IsScalarTower.algebraMap_apply R S L]
    rfl

lemma closureMap_alg (F : IntermediateField K L) (a : integralClosure R F) :
    algebraMap S L (closureMap (R := R) (S := S) F a) = algebraMap F L (a : F) := by
  exact IsIntegralClosure.algebraMap_mk' (R := R) (B := L) S _ (intermediateField_integral_coe F a)

private theorem card_subgroupOf_iff {G : Type*} [Group G] [Finite G] (I H : Subgroup G) :
    Nat.card (I.subgroupOf H) = Nat.card I ↔ I ≤ H := by
  constructor
  · intro h
    have hi : Nat.card (I ⊓ H : Subgroup G) = Nat.card I := by
      rw [← h]
      exact Nat.card_congr ((Subgroup.equivMapOfInjective (I.subgroupOf H) H.subtype Subtype.val_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.subgroupOf_map_subtype I H))).symm.toEquiv
    have he : I ⊓ H = I := Subgroup.eq_of_le_of_card_ge inf_le_left hi.ge
    exact inf_eq_left.mp he
  · intro h
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

set_option maxHeartbeats 1500000 in
theorem primesOver_fixingSubgroup_local
    {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥)
    (q : Ideal S) [q.IsMaximal] [q.LiesOver p] (F : IntermediateField K L) :
    let r := q.comap (closureMap (R := R) (S := S) F).toRingHom
    (r.ramificationIdx R = 1 ↔ q.inertia Gal(L/K) ≤ F.fixingSubgroup) ∧
    (r.ramificationIdx R = 1 ∧ r.inertiaDeg R = 1 ↔
      MulAction.stabilizer Gal(L/K) q ≤ F.fixingSubgroup) := by
  let A := integralClosure R F
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI : Algebra A S := (closureMap (R := R) (S := S) F).toRingHom.toAlgebra
  haveI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun a ↦ (closureMap (R := R) (S := S) F).commutes a |>.symm
  haveI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq fun a ↦ (closureMap_alg (R := R) (S := S) F a).symm
  let r := q.comap (closureMap (R := R) (S := S) F).toRingHom
  change (r.ramificationIdx R = 1 ↔ _) ∧ (_ ↔ _)
  haveI : IsDomain S := (IsIntegralClosure.equiv R S L (integralClosure R L)).toMulEquiv.isDomain _
  haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  haveI : IsDedekindDomain A := integralClosure.isDedekindDomain R K F
  haveI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  haveI : IsFractionRing A F := IsIntegralClosure.isFractionRing_of_finite_extension R K F A
  haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
  haveI : Module.Finite R A := IsIntegralClosure.finite R K F A
  haveI : Module.Finite A S := Module.Finite.of_restrictScalars_finite R A S
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  haveI : Module.IsTorsionFree R L := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  haveI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree (A := S) R L
  haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  haveI : FaithfulSMul A S := Algebra.IsAlgebraic.faithfulSMul_tower_top R A S
  haveI : Module.IsTorsionFree A S := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  haveI : Algebra.IsIntegral A S := Algebra.IsIntegral.tower_top R
  haveI : q.LiesOver r := ⟨rfl⟩
  haveI : r.IsMaximal := Ideal.IsMaximal.under A q
  haveI : r.LiesOver p := Ideal.LiesOver.tower_bot q r p
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 <| by
    intro a b h
    apply FaithfulSMul.algebraMap_injective R L
    rw [IsScalarTower.algebraMap_apply R A L a, IsScalarTower.algebraMap_apply R A L b, h]
  haveI : Module.IsTorsionFree R A := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have hr : r ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp r
  haveI : Ring.HasFiniteQuotients A := Ring.HasFiniteQuotients.of_module_finite R A
  letI : PerfectField p.ResidueField := by
    letI : Finite (R ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp
    letI : Field (R ⧸ p) := Ideal.Quotient.field p
    -- residue field of a maximal prime is the quotient
    letI : Finite p.ResidueField := Finite.of_surjective _ p.bijective_algebraMap_quotient_residueField.surjective
    infer_instance
  letI : PerfectField r.ResidueField := by
    letI : Finite (A ⧸ r) := Ring.HasFiniteQuotients.finiteQuotient hr
    letI : Field (A ⧸ r) := Ideal.Quotient.field r
    letI : Finite r.ResidueField := Finite.of_surjective _ r.bijective_algebraMap_quotient_residueField.surjective
    infer_instance
  let H := F.fixingSubgroup
  haveI : IsGaloisGroup Gal(L/K) R S := IsGaloisGroup.of_isFractionRing _ _ _ K L
  haveI : IsGaloisGroup H F L :=
    IsGaloisGroup.of_mulEquiv_algEquiv (IntermediateField.fixingSubgroupEquiv F) (fun _ _ ↦ rfl)
  haveI : IsGaloisGroup H A S := IsGaloisGroup.of_isFractionRing H A S F L
  have heR : Nat.card (q.inertia Gal(L/K)) = q.ramificationIdx R :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p q).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx p q Gal(L/K))
  have heA : Nat.card (q.inertia H) = q.ramificationIdx A :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := H) r q).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx r q H)
  have hdR : Nat.card (MulAction.stabilizer Gal(L/K) q) = q.ramificationIdx R * q.inertiaDeg R := by
    rw [Ideal.card_stabilizer_eq p q (G := Gal(L/K)),
      Ideal.ramificationIdxIn_eq_ramificationIdx p q Gal(L/K),
      Ideal.inertiaDegIn_eq_inertiaDeg p q Gal(L/K)]
  have hdA : Nat.card (MulAction.stabilizer H q) = q.ramificationIdx A * q.inertiaDeg A :=
    (Ideal.card_stabilizer_eq r q (G := H)).trans
      (congrArg₂ (· * ·) (Ideal.ramificationIdxIn_eq_ramificationIdx r q H)
        (Ideal.inertiaDegIn_eq_inertiaDeg r q H))
  have et := Ideal.ramificationIdx_tower (R := R) r q
  have ft := Ideal.inertiaDeg_tower (R := R) r q
  have hen := q.ramificationIdx_pos A
  have hfn := q.inertiaDeg_pos A
  constructor
  · rw [← card_subgroupOf_iff (q.inertia Gal(L/K)) H]
    change (r.ramificationIdx R = 1 ↔ Nat.card (q.inertia H) = Nat.card (q.inertia Gal(L/K)))
    rw [heA, heR, et]
    constructor <;> intro h
    · rw [h, one_mul]
    · exact (Nat.mul_left_cancel hen (by simpa [Nat.mul_comm] using h.symm))
  · rw [← card_subgroupOf_iff (MulAction.stabilizer Gal(L/K) q) H]
    change ((r.ramificationIdx R = 1 ∧ r.inertiaDeg R = 1) ↔
      Nat.card (MulAction.stabilizer H q) = Nat.card (MulAction.stabilizer Gal(L/K) q))
    rw [hdA, hdR, et, ft]
    constructor
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂,one_mul,one_mul]
    · intro h
      have hh : q.ramificationIdx A * q.inertiaDeg A =
          (r.ramificationIdx R * r.inertiaDeg R) * (q.ramificationIdx A * q.inertiaDeg A) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using h
      have hh' : r.ramificationIdx R * r.inertiaDeg R = 1 := by
        exact Nat.mul_right_cancel (Nat.mul_pos hen hfn) (by simpa using hh.symm)
      exact ⟨Nat.eq_one_of_mul_eq_one_right hh', Nat.eq_one_of_mul_eq_one_left hh'⟩
private theorem all_primesOver_iff
    {p : Ideal R} [p.IsMaximal] (F : IntermediateField K L)
    (P : Ideal (integralClosure R F) → Prop) :
    (∀ r ∈ p.primesOver (integralClosure R F), P r) ↔
      ∀ q ∈ p.primesOver S, P (q.comap (closureMap (R := R) (S := S) F).toRingHom) := by
  let A := integralClosure R F
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI : Algebra A S := (closureMap (R := R) (S := S) F).toRingHom.toAlgebra
  haveI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun a ↦ (closureMap (R := R) (S := S) F).commutes a |>.symm
  haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  haveI : Algebra.IsIntegral A S := Algebra.IsIntegral.tower_top R
  haveI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).2 (by
    intro a b hab
    apply Subtype.ext
    apply (algebraMap F L).injective
    have h := congrArg (algebraMap S L) hab
    change algebraMap S L (closureMap (R := R) (S := S) F a) =
      algebraMap S L (closureMap (R := R) (S := S) F b) at h
    simpa only [closureMap_alg] using h)
  constructor
  · rintro h q ⟨hq,hqp⟩
    let r := q.comap (closureMap (R := R) (S := S) F).toRingHom
    haveI : q.LiesOver r := ⟨rfl⟩
    haveI : r.IsPrime := Ideal.IsPrime.comap _
    haveI : r.LiesOver p := Ideal.LiesOver.tower_bot q r p
    exact h r ⟨inferInstance,inferInstance⟩
  · rintro h r ⟨hr,hrp⟩
    haveI : r.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal r p
    obtain ⟨q,hq,hqr⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) r
    haveI : q.LiesOver p := Ideal.LiesOver.trans q r p
    have heq : r = q.comap (closureMap (R := R) (S := S) F).toRingHom := Ideal.over_def q r
    rw [heq]
    exact h q ⟨inferInstance,inferInstance⟩

set_option maxHeartbeats 1000000 in
theorem primesOver_unramified_iff_inertia_le_fixingSubgroup
    {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) (F : IntermediateField K L) :
    (∀ r ∈ p.primesOver (integralClosure R F), r.ramificationIdx R = 1) ↔
    ∀ q ∈ p.primesOver S, q.inertia Gal(L/K) ≤ F.fixingSubgroup := by
  rw [all_primesOver_iff (S := S) F]
  constructor <;> intro h q hq
  · haveI := hq.1
    haveI := hq.2
    haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
    haveI : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q p
    exact (primesOver_fixingSubgroup_local hp q F).1.mp (h q hq)
  · haveI := hq.1
    haveI := hq.2
    haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
    haveI : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q p
    exact (primesOver_fixingSubgroup_local hp q F).1.mpr (h q hq)

set_option maxHeartbeats 1000000 in
theorem primesOver_split_iff_stabilizer_le_fixingSubgroup
    {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) (F : IntermediateField K L) :
    (∀ r ∈ p.primesOver (integralClosure R F), r.ramificationIdx R = 1 ∧ r.inertiaDeg R = 1) ↔
    ∀ q ∈ p.primesOver S, MulAction.stabilizer Gal(L/K) q ≤ F.fixingSubgroup := by
  rw [all_primesOver_iff (S := S) F]
  constructor <;> intro h q hq
  · haveI := hq.1
    haveI := hq.2
    haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
    haveI : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q p
    exact (primesOver_fixingSubgroup_local hp q F).2.mp (h q hq)
  · haveI := hq.1
    haveI := hq.2
    haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
    haveI : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q p
    exact (primesOver_fixingSubgroup_local hp q F).2.mpr (h q hq)

theorem SplitsCompletely.of_le {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥)
    {K' K'' : IntermediateField K L} (h : K' ≤ K'')
    (h'' : SplitsCompletely p K'') : SplitsCompletely p K' := by
  rw [splitsCompletely_def, primesOver_split_iff_stabilizer_le_fixingSubgroup (S := integralClosure R L) hp]
  rw [splitsCompletely_def, primesOver_split_iff_stabilizer_le_fixingSubgroup (S := integralClosure R L) hp] at h''
  intro q hq
  exact (h'' q hq).trans (IntermediateField.fixingSubgroup_antitone h)
end
end Ideal
