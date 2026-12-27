/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Proposition_1_78
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import NumberFields_Keune_2023.Ch1.Corollary_1_106
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Tactic.ComputeDegree

/-! # Proposition 1.55 · Keune, *Number Fields* -/

universe u

@[expose] public section

open NumberField

open scoped IntermediateField

namespace IsCyclotomicExtension.Rat

variable {K : Type u} [Field K] [CharZero K]
variable {ζ : K}

/-- The inverse-pair generator is real under every complex embedding, hence its
field has positive discriminant. This fixes the sign independently of the magnitude. -/
theorem discr_add_inv_pos_of_isPrimitiveRoot [NumberField K] {n : ℕ}
    (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) :
    0 < NumberField.discr ℚ⟮ζ + ζ⁻¹⟯ := by
  have ht : NumberField.IsTotallyReal ℚ⟮ζ + ζ⁻¹⟯ := by
    change NumberField.IsTotallyReal (IntermediateField.adjoin ℚ {ζ + ζ⁻¹}).toSubfield
    apply NumberField.isTotallyReal_iff_le_maximalRealSubfield.mpr
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨q, rfl⟩
      exact SubfieldClass.ratCast_mem (NumberField.maximalRealSubfield K) q
    · apply Set.singleton_subset_iff.mpr
      intro φ
      have hz : φ ζ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      have hi := Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz hn)
      rw [map_add, map_inv₀, hi, star_add]
      change (starRingEnd ℂ) (φ ζ) + (starRingEnd ℂ) ((starRingEnd ℂ) (φ ζ)) = _
      simp [add_comm]
  have hs := NumberField.sign_discr ℚ⟮ζ + ζ⁻¹⟯
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero] at hs
  exact Int.sign_eq_one_iff_pos.mp hs

/-- At conductor seven the negative value in the printed odd-prime branch is impossible. -/
theorem discr_seventh_add_inv_ne_printed [NumberField K] (hζ : IsPrimitiveRoot ζ 7) :
    NumberField.discr ℚ⟮ζ + ζ⁻¹⟯ ≠ -49 := by
  have h := discr_add_inv_pos_of_isPrimitiveRoot (by decide : 7 ≠ 0) hζ
  omega

open IntermediateField Module Matrix
open scoped NumberField

/-- Discriminant tower identity for a cyclotomic field and its real subfield.
The relative basis is (1,ζ); the absolute norm of ζ²−1 measures the relative discriminant. -/
theorem natAbs_discr_eq_real_discr_sq_mul_norm {K : Type*} [Field K] [NumberField K]
    {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m) :
    (NumberField.discr K).natAbs = (NumberField.discr ℚ⟮ζ+ζ⁻¹⟯).natAbs^2 *
      (Algebra.norm ℤ (hζ.toInteger^2-1)).natAbs := by
  classical
  let F := ℚ⟮ζ+ζ⁻¹⟯
  let z := hζ.toInteger
  let t₀ : F := AdjoinSimple.gen ℚ (ζ+ζ⁻¹)
  let t : 𝓞 F := ⟨t₀, by
    apply (isIntegral_algebraMap_iff (algebraMap F K).injective).mp
    exact (hζ.isIntegral (NeZero.pos m)).add (hζ.inv.isIntegral (NeZero.pos m))⟩
  have hz : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  have ht : z^2 + 1 = (algebraMap (𝓞 F) (𝓞 K) t) * z := by
    apply Subtype.ext
    change ζ^2+1=(ζ+ζ⁻¹)*ζ
    field_simp
  obtain ⟨b, hb0, hb1'⟩ := exists_relativeIntegralBasis_add_inv hζ hm
  change Basis (Fin 2) (𝓞 F) (𝓞 K) at b
  have hb1 : b 1 = z := Subtype.ext hb1'
  letI : Module.Free (𝓞 F) (𝓞 K) := Module.Free.of_basis b
  let N : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![0,-1;1,t]
  have hN : Algebra.leftMulMatrix b z = N := by
    rw [← Algebra.toMatrix_lmul_eq]
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_toMatrix]
    apply b.ext
    intro i
    rw [Matrix.toLin_self, Fin.sum_univ_two, LinearMap.mulLeft_apply]
    fin_cases i <;> simp [N, hb0, hb1, Algebra.smul_def]
    linear_combination ht
  let G : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![2,t;t,t^2-2]
  have hb (i : Fin 2) : b i = z^(i : ℕ) := by fin_cases i <;> simp [hb0,hb1]
  have hG : Algebra.traceMatrix (𝓞 F) b = G := by
    apply Matrix.ext
    intro i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb, hb, ← pow_add,
      Algebra.trace_eq_matrix_trace b, map_pow, hN]
    fin_cases i <;> fin_cases j <;>
      norm_num [N,G,Matrix.trace,Matrix.diag,Fin.sum_univ_two,pow_two,Matrix.mul_apply]
    ring
  have hdisc : Algebra.discr (𝓞 F) b = t^2-4 := by
    rw [Algebra.discr_def,hG,Matrix.det_fin_two]
    simp [G]
    ring
  have hnorm : Algebra.norm (𝓞 F) (z^2-1) = -(t^2-4) := by
    rw [Algebra.norm_eq_matrix_det b,map_sub,map_pow,map_one,hN,Matrix.det_fin_two]
    norm_num [N,pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply]
    ring
  have hn : (Algebra.norm ℤ (z^2-1)).natAbs = (Algebra.norm ℤ (t^2-4)).natAbs := by
    rw [← Algebra.norm_norm (R := ℤ) (S := 𝓞 F), hnorm, ← neg_one_mul, map_mul, Int.natAbs_mul]
    rw [Int.natAbs_of_isUnit (isUnit_neg_one.map (Algebra.norm ℤ)), one_mul]
  rw [← NumberField.discr_eq_discr K ((RingOfIntegers.basis F).smulTower b),
    Algebra.discr_smulTower_of_finite_bases, NumberField.discr_eq_discr,
    Fintype.card_fin, hdisc, Int.natAbs_mul, Int.natAbs_pow]
  rw [← hn]

private theorem discr_eq_prime_pow_of_norm_and_natAbs {K : Type*} [Field K] [NumberField K] {ζ : K} {m p e d : ℕ}
    [NeZero m] [IsCyclotomicExtension {m} ℚ K] (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m)
    (hp : 0 < p) (ha : (NumberField.discr K).natAbs = p ^ (e * 2 + d))
    (hb : (Algebra.norm ℤ (hζ.toInteger ^ 2 - 1)).natAbs = p ^ d) :
    NumberField.discr ℚ⟮ζ+ζ⁻¹⟯ = (p : ℤ)^e := by
  have h := natAbs_discr_eq_real_discr_sq_mul_norm hζ hm
  rw [ha, hb, pow_add, pow_mul] at h
  have hsq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp) h
  have hnat := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  have hpos := discr_add_inv_pos_of_isPrimitiveRoot (NeZero.ne m) hζ
  have hcast : ((NumberField.discr ℚ⟮ζ+ζ⁻¹⟯).natAbs : ℤ) = (p : ℤ)^e := by exact_mod_cast hnat.symm
  rwa [Int.natCast_natAbs, abs_of_pos hpos] at hcast

theorem discr_add_inv_prime_pow_odd {p r : ℕ} [Fact p.Prime] [NeZero r] [NumberField K]
    [IsCyclotomicExtension {p ^ r} ℚ K] (hζ : IsPrimitiveRoot ζ (p ^ r)) (hodd : p ≠ 2)
    (hgt : 4 < p ^ r) :
    NumberField.discr ℚ⟮ζ + ζ⁻¹⟯ =
      p ^ ((p ^ (r - 1) * ((p - 1) * r - 1) - 1) / 2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  have hp : p.Prime := Fact.out
  have hpge := hp.two_le
  let E : ℕ := p^k*((p-1)*(k+1)-1)
  change NumberField.discr _ = (p : ℤ)^((E-1)/2)
  have he : Odd E := (show Odd (p^k) from (hp.odd_of_ne_two hodd).pow).mul
    (Nat.Even.sub_odd (Nat.mul_pos (by omega : 0 < p-1) (by omega : 0 < k+1))
      ((hp.even_sub_one hodd).mul_right _) odd_one)
  have hexp : E = (E-1)/2*2+1 := by obtain ⟨n,hn⟩ := he; omega
  apply discr_eq_prime_pow_of_norm_and_natAbs (d := 1) hζ (by omega) hp.pos
  · rw [← hexp, discr_prime_pow_succ p k K]
    simp [E, Int.natAbs_mul, Int.natAbs_pow]
  · have hζ2 := hζ.pow_of_coprime 2 (Nat.coprime_two_left.mpr ((hp.odd_of_ne_two hodd).pow))
    have heq : hζ2.toInteger = hζ.toInteger^2 := Subtype.ext rfl
    rw [← heq, hζ2.norm_toInteger_sub_one_of_prime_ne_two hodd]
    simp

theorem discr_add_inv_prime_pow_two {r : ℕ} [NeZero r] [NumberField K]
    [IsCyclotomicExtension {2 ^ r} ℚ K] (hζ : IsPrimitiveRoot ζ (2 ^ r)) (hgt : 4 < 2 ^ r) :
    NumberField.discr ℚ⟮ζ + ζ⁻¹⟯ = 2 ^ (2 ^ (r - 2) * (r - 1) - 1) := by
  have hr : 3 ≤ r := by by_contra! h; interval_cases r <;> norm_num at hgt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 3 k] at *
  let e := 2^(k+1)*(k+2)-1
  change NumberField.discr _ = (2 : ℤ)^e
  apply discr_eq_prime_pow_of_norm_and_natAbs (p := 2) (d := 2) hζ (by omega) (by decide)
  · rw [discr_prime_pow_succ 2 (k+2) K]
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
      one_mul, Nat.reduceSub]
    change (2 : ℕ)^(2^(k+2)*(k+2)) = 2^(e*2+2)
    congr 1
    have hpos : 0 < 2^(k+1)*(k+2) := by positivity
    dsimp [e]
    rw [show 2^(k+2)*(k+2) = 2*(2^(k+1)*(k+2)) from by rw [pow_succ]; ring]
    omega
  · have hnorm := hζ.norm_toInteger_pow_sub_one_of_prime_pow_ne_two (s := 1)
      (show 1 ≤ k+2 by omega) (by
        rw [show k+2-1+1 = k+2 by omega, pow_succ, pow_succ]
        have : 0 < 2^k := Nat.two_pow_pos _
        omega)
    norm_num at hnorm ⊢
    rw [hnorm]
    decide

end IsCyclotomicExtension.Rat

/- The ambient dictionary reused by Proposition 1.111: the exact cyclotomic discriminant
(Proposition 1.54), the ring of integers `ℤ[ζ + ζ⁻¹] = 𝓞` of the real subfield (Corollary 1.52),
the sign input, and the maximal-real-subfield API. None of these is restated. -/

open Polynomial Module Matrix NumberField IntermediateField
open scoped IntermediateField NumberField
namespace IsCyclotomicExtension.Rat

theorem discr_add_inv_seven {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {7} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 7) :
    NumberField.discr ℚ⟮ζ + ζ⁻¹⟯ = 49 := by
  classical
  let F := ℚ⟮ζ + ζ⁻¹⟯
  let t : F := AdjoinSimple.gen ℚ (ζ + ζ⁻¹)
  have hc : t^3+t^2-2*t-1 = 0 := by
    apply Subtype.ext
    change (ζ+ζ⁻¹)^3+(ζ+ζ⁻¹)^2-2*(ζ+ζ⁻¹)-1 = 0
    have hs := hζ.geom_sum_eq_zero (by decide : 1 < 7)
    norm_num [Finset.sum_range_succ] at hs
    have hz : ζ ≠ 0 := hζ.ne_zero (by decide)
    field_simp
    linear_combination hs
  let P : ℤ[X] := X^3+X^2-C (2 : ℤ)*X-1
  have hm : P.Monic := by dsimp [P]; monicity!
  have he : aeval t P = 0 := by
    simpa only [P, map_sub, map_add, map_pow, map_mul, aeval_X, aeval_C, map_ofNat, map_one] using hc
  have ht : IsIntegral ℤ t := ⟨P,hm,he⟩
  have hi : Irreducible P := by
    apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (P.map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
        rw [hm.natDegree_map]
        dsimp [P]
        compute_degree!
      rw [hd]
      decide
    · intro x
      fin_cases x <;> norm_num [P, IsRoot, map_sub, map_add, map_pow, map_mul] <;> decide
  have hmin : minpoly ℤ t = P := eq_of_monic_of_associated (minpoly.monic ht) hm
    ((minpoly.irreducible ht).associated_of_dvd hi (minpoly.isIntegrallyClosed_dvd ht he))
  let S := Algebra.adjoin ℤ ({t} : Set F)
  letI : IsIntegralClosure S ℤ F := isIntegralClosure_adjoin_add_inv hζ (by decide)
  let e := IsIntegralClosure.equiv ℤ S F (𝓞 F)
  let pb := Algebra.adjoin.powerBasis' ht
  have hd : pb.dim = 3 := by
    rw [Algebra.adjoin.powerBasis'_dim, hmin]
    dsimp [P]
    compute_degree!
  let b : Basis (Fin 3) ℤ S := pb.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : b i = pb.gen ^ (i : ℕ) := by
    rw [show b i = pb.basis ((finCongr hd).symm i) from Basis.reindex_apply .., pb.basis_eq_pow]
    rfl
  have hcs : pb.gen^3+pb.gen^2-2*pb.gen-1 = 0 := by
    apply Subtype.ext
    simpa [pb, Algebra.adjoin.powerBasis'_gen, show ((2 : S) : F) = 2 from rfl] using hc
  let N : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 1, 0, 2; 0, 1, -1]
  have hN : Algebra.leftMulMatrix b pb.gen = N := by
    rw [← Algebra.toMatrix_lmul_eq]
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_toMatrix]
    apply b.ext
    intro j
    rw [Matrix.toLin_self, Fin.sum_univ_three, LinearMap.mulLeft_apply]
    fin_cases j <;> simp [N, hb] <;> ring_nf
    linear_combination hcs
  let G : Matrix (Fin 3) (Fin 3) ℤ := !![3, -1, 5; -1, 5, -4; 5, -4, 13]
  have hG : Algebra.traceMatrix ℤ b = G := by
    apply Matrix.ext
    intro i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb, hb, ← pow_add,
      Algebra.trace_eq_matrix_trace b, map_pow, hN]
    fin_cases i <;> fin_cases j <;> decide
  calc
    NumberField.discr F = Algebra.discr ℤ (b.map e.toLinearEquiv) := (NumberField.discr_eq_discr F _).symm
    _ = Algebra.discr ℤ b := (Algebra.discr_eq_discr_of_algEquiv b e).symm
    _ = G.det := by rw [Algebra.discr_def, hG]
    _ = 49 := by rw [Matrix.det_fin_three]; decide
end IsCyclotomicExtension.Rat
