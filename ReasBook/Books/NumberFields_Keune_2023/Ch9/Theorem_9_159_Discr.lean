/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Theorem_1_29
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NFQuarter
open NumberField Polynomial QuadraticField
open scoped NumberField
set_option backward.isDefEq.respectTransparency false
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]

set_option maxHeartbeats 1400000 in
lemma equiv_sqrt {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (x : K) (hx : x ^ 2 = (m : K)) : ∃ f : QuadraticField m ≃ₐ[ℚ] K, f (sqrt m) = x := by
  let F : ℚ[X] := X^2-C (m:ℚ)
  have hroot : eval₂ (Algebra.ofId ℚ K).toRingHom x F = 0 := by
    unfold F
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,hx]
    simp
  let f : QuadraticField m →ₐ[ℚ] K := AdjoinRoot.liftAlgHom (p := F) (Algebra.ofId ℚ K) x hroot
  have he : Module.finrank ℚ (QuadraticField m) = Module.finrank ℚ K := by
    rw [QuadraticField.finrank_eq_two,Algebra.IsQuadraticExtension.finrank_eq_two ℚ K]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) he).mp
    f.injective
  refine ⟨AlgEquiv.ofBijective f ⟨f.injective,hs⟩,?_⟩
  change f (sqrt m) = x
  exact AdjoinRoot.liftAlgHom_root F (Algebra.ofId ℚ K) x hroot

set_option maxHeartbeats 1400000 in
lemma discr_order (h : m % 4 ≠ 1) :
    NumberField.discr (QuadraticField m) = 4*m := by
  let L := QuadraticField m
  let b := oneSqrtBasis m
  have h0 : b 0 = 1 := by simp [b,oneSqrtBasis_apply]
  have h1 : b 1 = sqrt m := by simp [b,oneSqrtBasis_apply]
  have hi : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    fin_cases i
    · change IsIntegral ℤ (b 0); rw [h0];exact isIntegral_one
    · change IsIntegral ℤ (b 1)
      rw [h1]
      apply (NumberField.Quadratic.integralClosure_mem_iff_exists_add_sqrt m h _).mpr
      exact ⟨0,1,by simp⟩
  have he : Algebra.discr ℚ (integralBasis L) = Algebra.discr ℚ b := by
    apply Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral
    · intro i j
      let x : 𝓞 L := ⟨b j,hi j⟩
      rw [Module.Basis.toMatrix_apply]
      change IsIntegral ℤ ((integralBasis L).repr (algebraMap (𝓞 L) L x) i)
      rw [integralBasis_repr_apply]
      exact isIntegral_algebraMap
    · intro i j
      rw [Module.Basis.toMatrix_apply,integralBasis_apply]
      obtain ⟨r,s,e⟩ := (NumberField.Quadratic.integralClosure_mem_iff_exists_add_sqrt m h
        ((RingOfIntegers.basis L j : 𝓞 L) : L)).mp (RingOfIntegers.basis L j).property
      have et : algebraMap (𝓞 L) L (RingOfIntegers.basis L j) =
          (r:ℚ) • b 0 + (s:ℚ) • b 1 := by
        rw [h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one]
        simpa using e
      rw [et,map_add,map_smul,map_smul,Module.Basis.repr_self,Module.Basis.repr_self]
      fin_cases i <;> simp <;> exact isIntegral_algebraMap
  apply Int.cast_injective (α := ℚ)
  rw [NumberField.coe_discr,he,Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,h0,h1,one_mul,mul_one,
    ← sq,QuadraticField.sqrt_sq,QuadraticField.trace_sqrt]
  have e1 := Algebra.trace_algebraMap (R := ℚ) (S := QuadraticField m) 1
  have e2 := Algebra.trace_algebraMap (R := ℚ) (S := QuadraticField m) (m:ℚ)
  simp only [map_one,map_intCast,QuadraticField.finrank_eq_two] at e1 e2
  simp [e1,e2, nsmul_eq_mul]
  ring
end NFQuarter
