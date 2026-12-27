/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Identity

@[expose] public noncomputable section
namespace NFHalf
open NumberField QuadraticField
open scoped NumberField
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]

def w : QuadraticField m := (1 + sqrt m) / 2

set_option maxHeartbeats 1400000 in
lemma rel (h : m % 4 = 1) :
    w m ^ 2 = w m + (↑((m-1)/4:ℤ) : QuadraticField m) := by
  have he : (4:QuadraticField m)*↑((m-1)/4:ℤ) = m - 1 := by
    exact_mod_cast (show 4*((m-1)/4) = m - 1 by omega)
  unfold w
  have hs := QuadraticField.sqrt_sq m
  linear_combination hs/4 - he/4

set_option maxHeartbeats 1400000 in
lemma coords (h : m % 4 = 1) (y : QuadraticField m) :
    IsIntegral ℤ y ↔ ∃ r s : ℤ, y = r + s*w m := by
  change y ∈ integralClosure ℤ (QuadraticField m) ↔ _
  rw [NumberField.Quadratic.integralClosure_mem_iff_exists_half_add_sqrt m h]
  constructor
  · rintro ⟨a,b,hab,rfl⟩
    refine ⟨(a-b)/2,b,?_⟩
    have e : (2:QuadraticField m)*↑((a-b)/2:ℤ) = a - b := by
      exact_mod_cast (show 2*((a-b)/2) = a-b by omega)
    change ((a:QuadraticField m)+b*sqrt m)/2 = _
    unfold w
    linear_combination -e/2
  · rintro ⟨a,b,rfl⟩
    refine ⟨2*a+b,b,by omega,?_⟩
    unfold w
    change _ = ((↑(2*a+b:ℤ):QuadraticField m)+↑b*sqrt m)/2
    push_cast
    ring

set_option maxHeartbeats 1400000 in
lemma basis_half :
    ∃ b : Module.Basis (Fin 2) ℚ (QuadraticField m), b 0 = 1 ∧ b 1 = w m := by
  let v : Fin 2 → QuadraticField m := ![1,w m]
  let V := Submodule.span ℚ (Set.range v)
  have h0 : (1:QuadraticField m) ∈ V := Submodule.subset_span ⟨0,rfl⟩
  have h1 : w m ∈ V := Submodule.subset_span ⟨1,rfl⟩
  have hs : sqrt m ∈ V := by
    convert V.sub_mem (V.add_mem h1 h1) h0 using 1
    unfold w
    ring
  have he : ⊤ ≤ V := by
    rw [← (oneSqrtBasis m).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · simpa [oneSqrtBasis_apply] using h0
    · simpa [oneSqrtBasis_apply] using hs
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v he (by simp [QuadraticField.finrank_eq_two]),?_⟩
  simp [v]

set_option maxHeartbeats 1400000 in
lemma discr_order (h : m % 4 = 1) :
    NumberField.discr (QuadraticField m) = m := by
  let L := QuadraticField m
  obtain ⟨b,h0,h1⟩ := basis_half m
  have hi : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    fin_cases i
    · change IsIntegral ℤ (b 0);rw [h0];exact isIntegral_one
    · change IsIntegral ℤ (b 1);rw [h1,coords m h];exact ⟨0,1,by simp⟩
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
      obtain ⟨r,s,e⟩ := (coords m h
        ((RingOfIntegers.basis L j : 𝓞 L) : L)).mp (RingOfIntegers.basis L j).property
      have et : algebraMap (𝓞 L) L (RingOfIntegers.basis L j) =
          (r:ℚ) • b 0 + (s:ℚ) • b 1 := by
        rw [h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one]
        simpa using e
      rw [et,map_add,map_smul,map_smul,Module.Basis.repr_self,Module.Basis.repr_self]
      fin_cases i <;> simp <;> exact isIntegral_algebraMap
  apply Int.cast_injective (α := ℚ)
  rw [NumberField.coe_discr,he,Algebra.discr_def,Matrix.det_fin_two]

  have e1 := Algebra.trace_algebraMap (R := ℚ) (S := QuadraticField m) 1
  have e2 := Algebra.trace_algebraMap (R := ℚ) (S := QuadraticField m) (((m-1)/4:ℤ):ℚ)
  simp only [map_one,map_intCast,QuadraticField.finrank_eq_two,nsmul_eq_mul,Nat.cast_ofNat] at e1 e2
  have et : Algebra.trace ℚ (QuadraticField m) (w m) = 1 := by
    have ee : w m = (1/2:ℚ) • ((1:QuadraticField m)+sqrt m) := by
      rw [Algebra.smul_def,w,map_div₀,map_one,map_ofNat];ring
    rw [ee,map_smul,map_add,trace_sqrt,e1];norm_num
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,h0,h1,one_mul,mul_one,
    ← sq,one_pow,rel m h,map_add,e1,e2,et]
  have e : (4:ℚ)*↑((m-1)/4:ℤ) = m - 1 := by
    exact_mod_cast (show 4*((m-1)/4) = m-1 by omega)
  linear_combination e
end NFHalf
