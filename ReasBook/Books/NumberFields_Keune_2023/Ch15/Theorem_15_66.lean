/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_66_FiniteImage
public import NumberFields_Keune_2023.Ch15.Remark_15_63
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters

/-! # Theorem 15.42 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField.Modulus
open NFImage MulAction
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1600000 in
theorem finiteArtinDecomposition_eq_stabilizer (p : HeightOneSpectrum (𝓞 K))
    (q : Ideal.primesOver p.asIdeal (𝓞 L)) :
    finiteArtinDecomposition p q = stabilizer Gal(L/K) q.val := by
  ext σ
  change σ • q = q ↔ σ • q.val = q.val
  have he : (σ • q).val = σ • q.val := by
    rw [Ideal.pointwise_smul_def]
    change Ideal.map (galRestrict (𝓞 K) K L (𝓞 L) σ).toRingHom q.val = _
    refine congrArg (fun f : 𝓞 L →+* 𝓞 L => Ideal.map f q.val) ?_
    apply RingHom.ext
    intro x
    apply IsFractionRing.injective (𝓞 L) L
    exact algebraMap_galRestrict_apply (𝓞 K) σ x
  rw [← he, Subtype.val_inj]

set_option maxHeartbeats 1600000 in
/-- The shifted Artin map removes the finite-place factor of the principal
ideal and then inverts the global Artin value. The infinite branch needs
only the principal ideal. -/
def shiftedArtin (m : Modulus K) (p : Option (HeightOneSpectrum (𝓞 K)))
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L)) :
    m.oneModSubgroup →* (L ≃ₐ[K] L) where
  toFun a := (φ (match p with
    | some v => v.normalizedPrincipalIdeal K a.val
    | none => toPrincipalIdeal (𝓞 K) K a.val))⁻¹
  map_one' := by
    cases p with
    | none => simp
    | some v =>
      have h := HeightOneSpectrum.normalizedPrincipalIdeal_mul K v (1 : Kˣ) 1
      rw [one_mul] at h
      have he : v.normalizedPrincipalIdeal K (1 : Kˣ) = 1 := by
        exact (mul_left_cancel (show v.normalizedPrincipalIdeal K 1 * 1 =
          v.normalizedPrincipalIdeal K 1 * v.normalizedPrincipalIdeal K 1 by simpa using h)).symm
      simp [he]
  map_mul' := by
    intro a b
    cases p with
    | none => simp [mul_comm]
    | some v => simp [HeightOneSpectrum.normalizedPrincipalIdeal_mul, mul_comm]

set_option maxHeartbeats 1600000 in
/-- The shifted Artin map has image the decomposition group at the finite place. -/
theorem shiftedArtin_range_eq_finiteDecomposition
    (n : Modulus K) (p : HeightOneSpectrum (𝓞 K)) (P : PrimePowerCofactor n p)
    (q : Ideal.primesOver p.asIdeal (𝓞 L))
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L)) (hφ : n.IsArtinMapFor L φ) :
    (shiftedArtin P.fullCofactor (some p) φ).range = finiteArtinDecomposition p q := by
  letI := p.isMaximal
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val p.asIdeal
  rw [finiteArtinDecomposition_eq_stabilizer]
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact (stabilizer Gal(L/K) q.val).inv_mem ((finite_test P q.val φ hφ _).mp le_rfl a.val a.property)
  · apply (finite_test P q.val φ hφ _).mpr
    intro a ha
    exact inv_mem_iff.mp ⟨⟨a,ha⟩,rfl⟩

set_option maxHeartbeats 1600000 in
/-- The corresponding image at an infinite place. -/
theorem shiftedArtin_range_eq_infiniteDecomposition
    (n : Modulus K) (v : InfinitePlace K) (hv : v ∈ n.infinitePart)
    (w : InfinitePlace L) [w.1.LiesOver v.1]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L)) (hφ : n.IsArtinMapFor L φ) :
    (shiftedArtin (n.removeInfinitePlace v) none φ).range =
      infiniteArtinDecomposition (K := K) w := by
  rw [infiniteArtinDecomposition_eq_stabilizer]
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact (stabilizer Gal(L/K) w).inv_mem ((infinite_test n v w φ hφ _).mp le_rfl a.val a.property)
  · apply (infinite_test n v w φ hφ _).mpr
    intro a ha
    exact inv_mem_iff.mp ⟨⟨a,ha⟩,rfl⟩

end NumberField.Modulus
