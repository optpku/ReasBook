/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Trivial
public import NumberFields_Keune_2023.Ch15.Proposition_15_29
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_ArchIndex

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFSplit
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open InfinitePlace NFPowersGlobal
open scoped ComplexConjugate

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma positive_real (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (a : Kˣ)
    (v : InfinitePlace K) (hv : v.IsReal) (hpos : 0 ≤ v.embedding_of_isReal hv (a : K)) (z : ℂ) (hz : z ^ n = v.embedding (a : K)) :
    conj z = z := by
  by_cases hn1 : n = 1
  · rw [hn1,pow_one,← embedding_of_isReal_apply hv] at hz
    rw [hz,Complex.conj_ofReal]
  have hn2 : n = 2 := (sign_rule (by omega : 1 < n) hζ).resolve_right
    (fun h => (Fintype.card_eq_zero_iff.mp h).false ⟨v,hv⟩)
  subst n
  have hs : z ^ 2 = (Real.sqrt (v.embedding_of_isReal hv (a : K)) : ℂ) ^ 2 := by
    rw [hz,← Complex.ofReal_pow,Real.sq_sqrt hpos,embedding_of_isReal_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> simp [h]

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma positive_unramified [Algebra K L] (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (a : Kˣ)
    (x : L) (hx : x ^ n = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K ({x} : Set L) = ⊤)
    (v : InfinitePlace K) (ha : ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (a : K)) :
    v.IsUnramifiedIn L := by
  intro w hw
  by_contra h
  have hram : w.IsRamified K := h
  let u := w.comap (algebraMap K L)
  have ha' : ∀ hu : u.IsReal, 0 < u.embedding_of_isReal hu (a : K) :=
    by rw [show u = v from hw]; exact ha
  letI : Algebra K ℂ := u.embedding.toAlgebra
  let f : L →ₐ[K] ℂ :=
    { toRingHom := w.embedding
      commutes' := fun t => DFunLike.congr_fun hram.comap_embedding.symm t }
  let g : L →ₐ[K] ℂ :=
    { toRingHom := ComplexEmbedding.conjugate w.embedding
      commutes' := fun t => DFunLike.congr_fun hram.comap_embedding_conjugate.symm t }
  have he : f = g := by
    apply AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hgen)
    intro y hy
    have hxy : y = x := hy
    subst y
    exact (positive_real hn hζ a u hram.isReal (ha' hram.isReal).le (w.embedding x) (by
      rw [← map_pow,hx]
      exact DFunLike.congr_fun hram.comap_embedding.symm _)).symm
  exact hram.ne_conjugate (w₁ := w) (congrArg AlgHom.toRingHom he)

open NFHasse NFChange
set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Remove from an ideal the primes of zero exponent or trivial image. -/
lemma strip (s : Finset (HeightOneSpectrum (𝓞 K))) (H : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (hi : I ∈ H)
    (hs : ∀ p ∈ s, FractionalIdeal.count K p I ≠ 0 → HeightOneSpectrum.primeIdealUnit K p ∈ H) :
    outside s I ∈ H := by
  suffices I / outside s I ∈ H by simpa using H.div_mem hi this
  apply fractionalIdeal_mem_of_prime_factors
  intro p hp
  rw [div_eq_mul_inv,Units.val_mul,FractionalIdeal.count_mul K p (Units.ne_zero _)
    (Units.ne_zero _),Units.val_inv_eq_inv_val,FractionalIdeal.count_inv,outside_count] at hp
  by_cases h : p ∈ s
  · apply hs p h
    simpa [h] using hp
  · simp [h] at hp

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma restrict_divisor [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {U : Type u} [Field U] [NumberField U] [Algebra K U] [FiniteDimensional K U]
    [IsAbelianGalois K U] [Algebra L U] [IsScalarTower K L U]
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hl : ∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (hu : ∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 U) p.asIdeal) (a : Kˣ) :
    AlgEquiv.restrictNormalHom L (full K U (divisor s a)) = full K L (divisor s a) := by
  change divisor s a ∈ MonoidHom.eqLocus ((AlgEquiv.restrictNormalHom L).comp (full K U)) (full K L)
  apply fractionalIdeal_mem_of_prime_factors
  intro p hp
  have h : p ∉ s := fun h => hp (by rw [divisor,MonoidHom.comp_apply,outside_count,if_neg (not_not.mpr h)])
  exact NFReciprocity.down p (hl p h) (hu p h)

end NumberField.NFSplit
