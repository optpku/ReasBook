/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11
public import NumberFields_Keune_2023.Ch14.Proposition_14_62
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section
universe u
noncomputable section
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFDescent
open Modulus NFChange NFTransport NFReciprocity IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]

lemma unique (e : K ≃+* F) (t : globalRayCharacters K ≃* globalRayCharacters F)
    (ht : IsGlobalRayTransport e t) : t = globalEquiv e := by
  apply MulEquiv.ext
  intro χ
  obtain ⟨m,ψ,hψ⟩ := χ.property
  exact Subtype.ext ((ht m ψ χ hψ.symm).trans (global_transport_spec e m ψ χ hψ.symm).symm)

variable [Algebra K L] [Algebra F M] [FiniteDimensional K L] [FiniteDimensional F M]
  [IsAbelianGalois K L] [IsAbelianGalois F M]

set_option maxHeartbeats 2000000 in
lemma transport (e : K ≃+* F) (σ : L ≃+* M)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap F M (e x)) :
    (DirichletCharKernel F M).map (globalEquiv e.symm).toMonoidHom =
      DirichletCharKernel K L := by
  obtain ⟨m,h⟩ := NFCharacter.level K L
  let c := conjugate e σ hs
  let h' := to_level e σ hs m h
  ext χ
  constructor
  · rintro ⟨ψ,hψ,rfl⟩
    obtain ⟨ξ,hξ⟩ := (dual _ h').surjective ⟨ψ,hψ⟩
    have he := congrArg Subtype.val hξ
    change (dual _ h' ξ).val = ψ at he
    change globalEquiv e.symm ψ ∈ _
    rw [← he,dual_commute e σ hs m h]
    exact Subtype.property _
  · intro hχ
    obtain ⟨ξ,hξ⟩ := (dual _ h).surjective ⟨χ,hχ⟩
    refine ⟨_,(dual _ h' (ξ.comp c.symm.toMonoidHom)).property,?_⟩
    change globalEquiv e.symm (dual _ (to_level e σ hs m h) _).val = χ
    rw [dual_commute e σ hs m h]
    have he : (ξ.comp c.symm.toMonoidHom).comp c.toMonoidHom = ξ :=
      MonoidHom.ext fun x => congrArg ξ (c.symm_apply_apply x)
    change (dual _ h ((ξ.comp c.symm.toMonoidHom).comp c.toMonoidHom)).val = χ
    rw [he,hξ]

lemma equiv_kernel {E : Type u} [Field E] [NumberField E] [Algebra K E]
    [FiniteDimensional K E] [IsAbelianGalois K E] (f : L ≃ₐ[K] E) :
    DirichletCharKernel K L = DirichletCharKernel K E := by
  have he := transport (RingEquiv.refl K) f.toRingEquiv f.commutes
  have hi := transport (RingEquiv.refl K) (RingEquiv.refl E) (fun _ => rfl)
  exact he.symm.trans hi

set_option maxHeartbeats 2000000 in
lemma extension_eq {E : Type u} [Field E] [NumberField E] [Algebra K E]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (h : DirichletCharKernel K L = DirichletCharKernel K E) :
    extensionRayCharacters K L = extensionRayCharacters K E := by
  ext χ
  constructor
  · intro hχ
    obtain ⟨m,ψ,hψ,hp⟩ := hχ
    let x : globalRayCharacters K := ⟨χ,m,ψ,hψ⟩
    exact (kernel (L := E) x).mp (h ▸ (kernel (L := L) x).mpr ⟨m,ψ,hψ,hp⟩)
  · intro hχ
    obtain ⟨m,ψ,hψ,hp⟩ := hχ
    let x : globalRayCharacters K := ⟨χ,m,ψ,hψ⟩
    exact (kernel (L := L) x).mp (h.symm ▸ (kernel (L := E) x).mpr ⟨m,ψ,hψ,hp⟩)

end NumberField.NFDescent
end

noncomputable section
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFDescent
open Modulus NFChange NFTransport NFReciprocity IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]

set_option maxHeartbeats 2000000 in
omit [NumberField K] [NumberField L] in
lemma sup_abelian [Algebra K L] [IsGalois K L] (F E : IntermediateField K L)
    [IsAbelianGalois K F] [IsAbelianGalois K E] (hs : F ⊔ E = ⊤) :
    IsAbelianGalois K L := by
  let rF : Gal(L/K) →* Gal(F/K) := AlgEquiv.restrictNormalHom F
  let rE : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  let ρ : Gal(L/K) →* Gal(F/K) × Gal(E/K) := rF.prod rE
  have hkF : rF.ker = F.fixingSubgroup := by
    exact IntermediateField.restrictNormalHom_ker F
  have hkE : rE.ker = E.fixingSubgroup := by
    exact IntermediateField.restrictNormalHom_ker E
  have hker : ρ.ker = ⊥ := by
    calc
      ρ.ker = rF.ker ⊓ rE.ker := by
        ext σ
        simp only [MonoidHom.mem_ker, Subgroup.mem_inf]
        change (rF σ, rE σ) = (1, 1) ↔ rF σ = 1 ∧ rE σ = 1
        exact Prod.mk.injEq _ _ _ _ |>.to_iff
      _ = F.fixingSubgroup ⊓ E.fixingSubgroup := by rw [hkF, hkE]
      _ = (F ⊔ E).fixingSubgroup := by
        rw [IntermediateField.fixingSubgroup_sup]
      _ = ⊥ := by rw [hs, IntermediateField.fixingSubgroup_top]
  have hinj : Function.Injective ρ :=
    ρ.ker_eq_bot_iff.mp hker
  have hcomm : IsMulCommutative Gal(L/K) := by
    constructor
    constructor
    intro σ τ
    apply hinj
    rw [map_mul, map_mul, mul_comm]
  have hab : IsAbelianGalois K L :=
    { toIsGalois := inferInstance
      toIsMulCommutative := hcomm }
  exact hab

variable [Algebra K L] [Algebra K M] [IsAbelianGalois K L] [IsAbelianGalois K M]

set_option maxHeartbeats 2000000 in
/-- Both extensions inside a single finite abelian extension, with their original embeddings. -/
lemma joint (K L M : Type u) [Field K] [Field L] [Field M]
    [NumberField K] [NumberField L] [NumberField M] [Algebra K L] [Algebra K M]
    [IsAbelianGalois K L] [IsAbelianGalois K M] :
    ∃ (N : Type u) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsAbelianGalois K N)
      (A B : IntermediateField K N), Nonempty (L ≃ₐ[K] A) ∧ Nonempty (M ≃ₐ[K] B) ∧ A ⊔ B = ⊤ := by
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let g : M →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let S := f.fieldRange
  let T := g.fieldRange
  let eS : L ≃ₐ[K] S := f.equivFieldRange
  let eT : M ≃ₐ[K] T := g.equivFieldRange
  letI : IsAbelianGalois K S := IsAbelianGalois.of_algHom eS.symm.toAlgHom
  letI : IsAbelianGalois K T := IsAbelianGalois.of_algHom eT.symm.toAlgHom
  letI : FiniteDimensional K S := FiniteDimensional.of_injective eS.symm.toLinearMap eS.symm.injective
  letI : FiniteDimensional K T := FiniteDimensional.of_injective eT.symm.toLinearMap eT.symm.injective
  let N := S ⊔ T
  letI : Normal K N := IntermediateField.normal_sup (F := K) (K := AlgebraicClosure K) S T
  letI : FiniteDimensional K N := by
    change FiniteDimensional K ↥(S ⊔ T)
    infer_instance
  letI : NumberField N := NumberField.of_module_finite K N
  letI : IsGalois K N := by constructor
  have hS : S ≤ N := le_sup_left
  have hT : T ≤ N := le_sup_right
  let A : IntermediateField K N := IntermediateField.restrict hS
  let B : IntermediateField K N := IntermediateField.restrict hT
  let a := eS.trans (IntermediateField.restrict_algEquiv hS)
  let b := eT.trans (IntermediateField.restrict_algEquiv hT)
  letI : IsAbelianGalois K A := IsAbelianGalois.of_algHom a.symm.toAlgHom
  letI : IsAbelianGalois K B := IsAbelianGalois.of_algHom b.symm.toAlgHom
  have hs : A ⊔ B = ⊤ := by
    apply IntermediateField.lift_injective N
    exact (IntermediateField.lift_sup K N A B).trans
      ((congrArg₂ (fun R W : IntermediateField K (AlgebraicClosure K) => R ⊔ W)
        (IntermediateField.lift_restrict hS) (IntermediateField.lift_restrict hT)).trans
        (IntermediateField.lift_top K N).symm)
  exact ⟨↥N,inferInstance,inferInstance,inferInstance,sup_abelian A B hs,A,B,⟨a⟩,⟨b⟩,hs⟩

set_option maxHeartbeats 2000000 in
lemma class_unique (h : DirichletCharKernel K L = DirichletCharKernel K M) :
    Nonempty (L ≃ₐ[K] M) := by
  obtain ⟨N,fN,nN,aN,gN,A,B,⟨a⟩,⟨b⟩,_⟩ := joint K L M
  have he := extension_eq ((equiv_kernel a).symm.trans (h.trans (equiv_kernel b)))
  have he' : A = B := le_antisymm
    ((intermediateField_le_iff_extensionRayCharacters_le A B).mpr he.le)
    ((intermediateField_le_iff_extensionRayCharacters_le B A).mpr he.ge)
  subst B
  exact ⟨a.trans b.symm⟩

end NumberField.NFDescent
end

noncomputable section
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFDescent
open Modulus NFChange NFTransport NFReciprocity IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]

section
variable {F L F' L' : Type u} [Field F] [Field L] [Field F'] [Field L']
  [NumberField F] [NumberField L] [NumberField F'] [NumberField L']
  [Algebra F L] [Algebra F' L']

set_option maxHeartbeats 2000000 in
omit [NumberField F] [NumberField L] [NumberField F'] [NumberField L'] in
lemma abelian_transport (eF : F ≃+* F') (eL : L ≃+* L')
    (h : (algebraMap F' L').comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap F L)) [IsAbelianGalois F L] :
    IsAbelianGalois F' L' := by
  letI : IsGalois F' L' := IsGalois.of_equiv_equiv h
  let lift (σ : L' ≃ₐ[F'] L') : L ≃ₐ[F] L :=
    { __ := eL.trans (σ.toRingEquiv.trans eL.symm)
      commutes' x := by
        change eL.symm (σ (eL (algebraMap F L x))) = algebraMap F L x
        rw [← show algebraMap F' L' (eF x) = eL (algebraMap F L x) from DFunLike.congr_fun h x,
          σ.commutes]
        rw [show algebraMap F' L' (eF x) = eL (algebraMap F L x) from DFunLike.congr_fun h x,
          eL.symm_apply_apply] }
  have lift_apply (σ : L' ≃ₐ[F'] L') (x : L) : lift σ x = eL.symm (σ (eL x)) := rfl
  refine { is_comm.comm := ?_ }
  intro σ τ
  apply AlgEquiv.ext
  intro x
  have hc := congrArg (fun f : L ≃ₐ[F] L => eL (f (eL.symm x))) (mul_comm (lift σ) (lift τ))
  simpa only [AlgEquiv.mul_apply, lift_apply, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] using hc

end
variable {F K L : Type u} [Field F] [Field K] [Field L]
  [NumberField F] [NumberField K] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
  [IsGalois F K]

variable [IsAbelianGalois K L]

omit [NumberField F] [NumberField K] [NumberField L] [IsAbelianGalois K L] in
lemma prolong [IsGalois F L] (τ : Gal(K/F)) :
    ∃ σ : Gal(L/F), ∀ x : K, σ (algebraMap K L x) = algebraMap K L (τ x) := by
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := K) L τ
  refine ⟨σ,fun x => ?_⟩
  rw [← hσ]
  exact (σ.restrictNormal_commutes K x).symm

set_option maxHeartbeats 2000000 in
omit [NumberField F] [IsGalois F K] in
/-- Twist the base algebra by the inverse automorphism. Kernel equality
identifies the twisted extension with the original one over K. -/
lemma lift_aut (τ : Gal(K/F))
    (h : (DirichletCharKernel K L).map (globalEquiv τ.symm.toRingEquiv).toMonoidHom =
      DirichletCharKernel K L) :
    ∃ σ : Gal(L/F), ∀ x : K, σ (algebraMap K L x) = algebraMap K L (τ x) := by
  classical
  let T := ULift.{0} L
  letI : Field T := inferInstanceAs (Field (ULift.{0} L))
  let e : L ≃+* T := ULift.ringEquiv.symm
  letI : NumberField T := NumberField.of_ringEquiv L T e
  letI : Algebra K T := ((e.toRingHom.comp (algebraMap K L)).comp τ.symm.toRingHom).toAlgebra
  letI : Module K T := (inferInstance : Algebra K T).toModule
  have hcomp : (algebraMap K T).comp τ.toRingEquiv.toRingHom = e.toRingHom.comp (algebraMap K L) := by
    apply RingHom.ext
    intro x
    change e (algebraMap K L (τ.symm (τ x))) = e (algebraMap K L x)
    rw [AlgEquiv.symm_apply_apply]
  letI : IsAbelianGalois K T := abelian_transport τ.toRingEquiv e hcomp
  have ht := transport τ.toRingEquiv e (fun x => (DFunLike.congr_fun hcomp x).symm)
  have he : DirichletCharKernel K T = DirichletCharKernel K L := by
    apply (Subgroup.map_injective (globalEquiv τ.symm.toRingEquiv).injective)
    exact ht.trans h.symm
  obtain ⟨g⟩ := class_unique he
  let r : L ≃+* L := e.trans g.toRingEquiv
  have hr (x : K) : r (algebraMap K L x) = algebraMap K L (τ x) := by
    change g (e (algebraMap K L x)) = _
    rw [← show algebraMap K T (τ x) = e (algebraMap K L x) from DFunLike.congr_fun hcomp x,
      AlgEquiv.commutes]
  let σ : L ≃ₐ[F] L :=
    { __ := r
      commutes' x := by
        change r (algebraMap F L x) = algebraMap F L x
        rw [IsScalarTower.algebraMap_apply F K L, hr, AlgEquiv.commutes] }
  exact ⟨σ, hr⟩

set_option maxHeartbeats 2000000 in
lemma galois_of_lifts
    (h : ∀ τ : Gal(K/F), ∃ σ : Gal(L/F), ∀ x : K, σ (algebraMap K L x) = algebraMap K L (τ x)) :
    IsGalois F L := by
  classical
  choose s hs using h
  let j : (K ≃ₐ[F] K) × (L ≃ₐ[K] L) → (L ≃ₐ[F] L) :=
    fun a => s a.1 * a.2.restrictScalars F
  have hj : Function.Injective j := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have ha : a = a' := by
      apply AlgEquiv.ext
      intro x
      have he := DFunLike.congr_fun h (algebraMap K L x)
      change s a (b (algebraMap K L x)) = s a' (b' (algebraMap K L x)) at he
      rw [b.commutes,b'.commutes,hs,hs] at he
      exact (algebraMap K L).injective he
    subst a'
    have he : b.restrictScalars F = b'.restrictScalars F := mul_left_cancel h
    exact Prod.ext rfl (AlgEquiv.restrictScalars_injective F he)
  have hc := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    Module.finrank_mul_finrank] at hc
  have hle := Nat.card_le_card_of_injective (fun x : L ≃ₐ[F] L => x.toAlgHom) (fun a b h => AlgEquiv.ext (fun x => DFunLike.congr_fun h x))
  exact IsGalois.of_card_aut_eq_finrank F L (le_antisymm
    (hle.trans (card_algHom_le_finrank F L L)) hc)
end NumberField.NFDescent
end
