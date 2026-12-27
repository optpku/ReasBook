/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_40_Large
public import NumberFields_Keune_2023.Ch14.Remark_14_31
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

namespace NumberField

open Modulus

universe u

namespace NFExist
open NFHasse NFDescent
open _root_.IntermediateField
open scoped NumberField nonZeroDivisors
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
lemma exists_under_roots {K : Type u} [Field K] [NumberField K] {n : ℕ}
    (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) (X : Subgroup (globalRayCharacters K))
    (hX : Finite X) (hpow : ∀ χ ∈ X, χ ^ n = 1) : HasClassFieldFor K X := by
  obtain ⟨d,hd⟩ := common_level X hX
  obtain ⟨s,hdiv,hs,hpr⟩ := large_set hn d
  let S := (s : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
  have hS : S.Finite := s.finite_toSet
  have he : hS.toFinset = s := by ext p;exact hS.mem_toFinset
  let L := nthRootSUnitsAdjoin n S
  letI : FiniteDimensional K L := finite_model hn hζ hS
  letI : NumberField L := NumberField.of_module_finite K L
  obtain ⟨r,hr⟩ := deep_class hn hζ hS hdiv (by rw [he];exact hpr)
    (isNthRootSUnitsExtension_nthRootSUnitsAdjoin n hn S)
  obtain ⟨m,hm,hi,hf,ht⟩ := deep_level s d hs r
  obtain ⟨_,_,hg,hk⟩ := hr m hi hf ht
  letI : IsAbelianGalois K L := hg
  apply subfield_exists (L := L) X hX
  rw [hk]
  intro χ hχ
  exact ⟨level_mono hm (show χ.val ∈ levelRayCharacters d from hd hχ),hpow χ hχ⟩

set_option maxHeartbeats 2000000 in
lemma descend_over {K V : Type u} [Field K] [NumberField K] [Field V] [NumberField V]
    [Algebra K V] [FiniteDimensional K V] [IsAbelianGalois K V]
    {n : ℕ} (hn : 0 < n) (hζ : (primitiveRoots n V).Nonempty)
    (X : Subgroup (globalRayCharacters K)) (hX : Finite X)
    (hp : ∀ χ ∈ X, χ ^ n = 1) : HasClassFieldFor K X := by
  apply HasClassFieldFor.of_map_conorm (K' := V) X hX
  refine exists_under_roots hn hζ (X.map (conorm K V)) (NFDescent.finite_map _ X hX) ?_
  rintro _ ⟨χ,hχ,rfl⟩
  rw [← map_pow,hp χ hχ,map_one]

set_option maxHeartbeats 2000000 in
/-- The existence theorem for subgroups of the actual global character group. -/
lemma exists_global {K : Type u} [Field K] [NumberField K]
    (X : Subgroup (globalRayCharacters K)) (hX : Finite X) : HasClassFieldFor K X := by
  let n := Nat.card X
  have hn : 0 < n := Nat.card_pos
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  let V := K⟮z⟯
  letI := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) z)
  letI : NumberField V := NumberField.of_module_finite K V
  let x : V := ⟨z,mem_adjoin_simple_self K z⟩
  have hx : IsPrimitiveRoot x n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  letI := hz.intermediateField_adjoin_isCyclotomicExtension K
  letI := IsCyclotomicExtension.isAbelianGalois {n} K V
  refine descend_over (V := V) hn ⟨x,(mem_primitiveRoots hn).mpr hx⟩ X hX ?_
  intro χ hχ
  exact congrArg (fun a : X => a.val) (pow_card_eq_one' (x := (⟨χ,hχ⟩ : X)))

end NFExist

set_option maxHeartbeats 2000000 in
/-- Every finite group of Dirichlet characters of a number field is realized
as the kernel of conorm to an abelian extension in the fixed closure. -/
theorem exists_abelianClassField_for_dirichletCharacters {K : Type u} [Field K]
    [NumberField K] (X : Subgroup (rayClassLimit K →* ℂˣ))
    (hX : Finite X) (hglobal : X ≤ globalRayCharacters K) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (hE : NumberField E),
      letI := hE
      IsAbelianGalois K E ∧ extensionRayCharacters K E = X := by
  let Y := X.subgroupOf (globalRayCharacters K)
  have hY : Finite Y := Finite.of_injective _ (Subgroup.subgroupOfEquivOfLe hglobal).injective
  obtain ⟨E,hE,_,d,g,h⟩ := NFExist.exists_global Y hY
  refine ⟨E,hE,g,?_⟩
  ext χ
  constructor
  · intro hχ
    have hg : χ ∈ globalRayCharacters K := by
      obtain ⟨m,ψ,hψ,_⟩ := hχ
      exact ⟨m,ψ,hψ⟩
    have hy : (⟨χ,hg⟩ : globalRayCharacters K) ∈ DirichletCharKernel K E :=
      (NFTransport.kernel _).mpr hχ
    rw [h] at hy
    exact hy
  · intro hχ
    apply (NFTransport.kernel (⟨χ,hglobal hχ⟩ : globalRayCharacters K) (L := E)).mp
    rw [h]
    exact hχ

end NumberField
