/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_44_Reduction
public import Mathlib.NumberTheory.NumberField.Norm
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFCyclo
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L] {n : ℕ}

set_option maxHeartbeats 1800000 in
lemma ideal_power [IsCyclotomicExtension {n} K L] (hn : n ≠ 0)
    (x : 𝓞 L) (hx : x ^ n = 1) (I : Ideal (𝓞 K)) (hi : I ≠ 0)
    (hc : ∀ p : HeightOneSpectrum (𝓞 K), I ≤ p.asIdeal → (n : 𝓞 K) ∉ p.asIdeal) :
    full K L (FractionalIdeal.mk0 K ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩) • x =
      x ^ I.absNorm := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hi rfl).elim
  | h₂ I h =>
    have he : I = 1 := (Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm
    subst I
    change full K L (FractionalIdeal.mk0 K 1) • x = x ^ Ideal.absNorm 1
    rw [map_one,map_one,one_smul,map_one,pow_one]
  | h₃ I J hI hJ ih =>
    let p : HeightOneSpectrum (𝓞 K) := ⟨J,Ideal.isPrime_of_prime hJ,hJ.ne_zero⟩
    let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
    let B : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hJ.ne_zero⟩
    have hp := hc p Ideal.mul_le_right
    have hh : full K L (FractionalIdeal.mk0 K A) • x = x ^ I.absNorm :=
      ih hI (fun q h => hc q (Ideal.mul_le_left.trans h))
    have he : full K L (FractionalIdeal.mk0 K B) • x = x ^ J.absNorm :=
      frob_power hn p hp x hx
    change full K L (FractionalIdeal.mk0 K (B * A)) • x = _
    rw [map_mul,map_mul,mul_smul,hh,smul_pow',he,← pow_mul,map_mul]
open scoped ComplexConjugate
set_option maxHeartbeats 1800000 in
lemma norm_positive (α : Kˣ)
    (hα : ∀ w : InfinitePlace K, ∀ hw : w.IsReal, 0 < w.embedding_of_isReal hw (α : K)) :
    0 < Algebra.norm ℚ (α : K) := by
  let c (σ : K →ₐ[ℚ] ℂ) : K →ₐ[ℚ] ℂ :=
    RingHom.equivRatAlgHom (ComplexEmbedding.conjugate σ.toRingHom)
  let f (σ : K →ₐ[ℚ] ℂ) := σ (α : K) / (‖σ (α : K)‖ : ℂ)
  have hnon (σ : K →ₐ[ℚ] ℂ) : σ (α : K) ≠ 0 := by
    intro hz
    exact α.ne_zero (σ.injective (by simpa using hz))
  have hf (σ : K →ₐ[ℚ] ℂ) : f σ * f (c σ) = 1 := by
    change (σ (α : K) / (‖σ (α : K)‖ : ℂ)) *
      (conj (σ (α : K)) / (‖conj (σ (α : K))‖ : ℂ)) = 1
    rw [Complex.norm_conj, div_mul_div_comm, Complex.mul_conj']
    have hn : (‖σ (α : K)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hnon σ)
    rw [pow_two, div_self (mul_ne_zero hn hn)]
  have hfixed (σ : K →ₐ[ℚ] ℂ) (hc : c σ = σ) : f σ = 1 := by
    let w := InfinitePlace.mk σ.toRingHom
    have hr : ComplexEmbedding.IsReal σ.toRingHom :=
      ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom hc)
    have hwr : w.IsReal := ⟨_,hr,rfl⟩
    have hpos := hα w hwr
    have he : σ (α : K) = (w.embedding_of_isReal hwr (α : K) : ℂ) := by
      rw [InfinitePlace.embedding_of_isReal_apply]
      exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hr).symm _
    dsimp [f]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self (by exact_mod_cast hpos.ne')
  have hp : ∏ σ : K →ₐ[ℚ] ℂ, f σ = 1 := by
    apply Finset.prod_ninvolution c hf (fun σ h => fun he => h (hfixed σ he))
      (fun _ => Finset.mem_univ _)
    intro σ
    ext x
    exact star_star _
  have hmul : (∏ σ : K →ₐ[ℚ] ℂ, σ (α : K)) =
      ∏ σ : K →ₐ[ℚ] ℂ, (‖σ (α : K)‖ : ℂ) := by
    calc
      _ = (∏ σ : K →ₐ[ℚ] ℂ, f σ) * (∏ σ : K →ₐ[ℚ] ℂ, (‖σ (α : K)‖ : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro σ _
        dsimp [f]
        rw [div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr (hnon σ))]
      _ = _ := by rw [hp, one_mul]

  have H := Algebra.norm_eq_prod_embeddings ℚ ℂ (α : K)
  rw [hmul] at H
  have He : (Algebra.norm ℚ (α : K) : ℝ) =
      ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (α : K)‖ := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_prod,Complex.ofReal_ratCast,eq_ratCast] using H
  have hp : 0 < (Algebra.norm ℚ (α : K) : ℝ) := by
    rw [He]
    exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hnon σ)
  exact_mod_cast hp

set_option maxHeartbeats 1800000 in
lemma norm_one (a : 𝓞 K) (ha : a - 1 ∈ Ideal.span {(n : 𝓞 K)}) :
    (n : ℤ) ∣ Algebra.norm ℤ a - 1 := by
  let I := Ideal.span {(n : ℤ)}
  let f := Ideal.Quotient.mk I
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have hz : f (n : ℤ) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp ha
  have he : f.mapMatrix (Algebra.leftMulMatrix b a) = 1 := by
    rw [sub_eq_iff_eq_add.mp hz',map_add,map_mul,map_natCast,map_one,map_add,map_mul,
      map_natCast,map_one]
    have he' : (n : (ℤ ⧸ I)) = 0 := by rw [← map_natCast f];exact hz
    have hh := congrArg (algebraMap (ℤ ⧸ I) (Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (ℤ ⧸ I))) he'
    rw [map_natCast,map_zero] at hh
    rw [hh,zero_mul,zero_add]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rw [map_sub,map_one,Algebra.norm_eq_matrix_det b,RingHom.map_det,he,Matrix.det_one,sub_self]
set_option maxHeartbeats 1800000 in
lemma clear (m : Modulus K) (α : Kˣ) (hα : α ∈ m.oneModSubgroup) :
    ∃ a b : 𝓞 K, b ≠ 0 ∧ (α : K) * (b : K) = (a : K) ∧
      a - 1 ∈ m.finitePart ∧ b - 1 ∈ m.finitePart := by
  by_cases ht : m.finitePart = ⊤
  · obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (𝓞 K)⁰ (α : K)
    exact ⟨a,b,nonZeroDivisors.ne_zero b.property,h,by rw [ht]; trivial,by rw [ht]; trivial⟩
  obtain ⟨a,b,hab,hb⟩ := exists_integralNumerator m
    ⟨α, m.oneModSubgroupFinitePart_le_primeToSubgroup
      ((mem_oneModSubgroupFinitePart_iff m).mpr hα.1)⟩
  change (α : K) * (b : K) = (a : K) at hab
  have hbmem : b - 1 ∈ m.finitePart := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub,hb,map_one,sub_self])
  have hb0 : b ≠ 0 := by
    intro he
    apply ht
    apply (Ideal.eq_top_iff_one _).mpr
    simpa [he] using m.finitePart.neg_mem hbmem
  have habmem : a - b ∈ m.finitePart := by
    apply (mem_finitePart_iff_valuations m _).mpr
    intro q hq
    rw [← q.valuation_of_algebraMap (K := K)]
    change q.valuation K ((a : K) - (b : K)) ≤ _
    rw [← hab, ← sub_one_mul, map_mul, q.valuation_of_algebraMap]
    calc
      _ ≤ q.valuation K ((α : K) - 1) * 1 := mul_le_mul_right (q.intValuation_le_one b) _
      _ ≤ _ := by simpa using hα.1 q hq
  exact ⟨a,b,hb0,hab,by simpa using m.finitePart.add_mem habmem hbmem,hbmem⟩

set_option maxHeartbeats 1800000 in
lemma compare (α : Kˣ) (hp : 0 < Algebra.norm ℚ (α : K)) (a b : 𝓞 K)
    (h : (α : K) * (b : K) = (a : K))
    (ha : a - 1 ∈ Ideal.span {(n : 𝓞 K)}) (hb : b - 1 ∈ Ideal.span {(n : 𝓞 K)}) :
    (Algebra.norm ℤ a).natAbs ≡ (Algebra.norm ℤ b).natAbs [MOD n] := by
  have hab : (Algebra.norm ℤ a : ℚ) = Algebra.norm ℚ (α : K) * (Algebra.norm ℤ b : ℚ) := by
    rw [Algebra.coe_norm_int,Algebra.coe_norm_int,← h,map_mul]
  have hiff : 0 ≤ Algebra.norm ℤ a ↔ 0 ≤ Algebra.norm ℤ b := by
    have hh : 0 ≤ (Algebra.norm ℤ a : ℚ) ↔ 0 ≤ (Algebra.norm ℤ b : ℚ) := by
      rw [hab,mul_nonneg_iff_of_pos_left hp]
    exact_mod_cast hh
  have hd := dvd_sub (norm_one b hb) (norm_one a ha)
  rw [sub_sub_sub_cancel_right] at hd
  rw [Nat.modEq_iff_dvd,Int.natCast_natAbs,Int.natCast_natAbs]
  by_cases h' : 0 ≤ Algebra.norm ℤ a
  · rwa [abs_of_nonneg h',abs_of_nonneg (hiff.mp h')]
  · rw [abs_of_neg (lt_of_not_ge h'),abs_of_neg (lt_of_not_ge (mt hiff.mpr h')),
      show -Algebra.norm ℤ b - -Algebra.norm ℤ a = -(Algebra.norm ℤ b - Algebra.norm ℤ a) by ring,Int.dvd_neg]
    exact hd
end NumberField.NFCyclo
