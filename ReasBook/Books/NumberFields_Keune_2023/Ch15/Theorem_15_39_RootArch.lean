/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_29
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_ArchIndex

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open InfinitePlace NFPowersGlobal
open scoped ComplexConjugate

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma root_real (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (m : Modulus K) (hm : m.infinitePart = Set.univ)
    (a : Kˣ) (ha : a ∈ nthPowerOneMod n m)
    (v : InfinitePlace K) (hv : v.IsReal) (z : ℂ) (hz : z ^ n = v.embedding (a : K)) :
    conj z = z := by
  by_cases hn1 : n = 1
  · rw [hn1,pow_one,← embedding_of_isReal_apply hv] at hz
    rw [hz,Complex.conj_ofReal]
  have hn2 : n = 2 := (sign_rule (by omega : 1 < n) hζ).resolve_right
    (fun h => (Fintype.card_eq_zero_iff.mp h).false ⟨v,hv⟩)
  subst n
  have hpos : 0 ≤ v.embedding_of_isReal hv (a : K) := by
    obtain ⟨_,⟨b,_,rfl⟩,c,hc,rfl⟩ := Subgroup.mem_sup.mp ha
    change 0 ≤ v.embedding_of_isReal hv (((b : K)^2) * (c : K))
    rw [map_mul,map_pow]
    exact mul_nonneg (sq_nonneg _) (hc.2 v (hm.symm ▸ Set.mem_univ v) hv).le
  have hs : z ^ 2 = (Real.sqrt (v.embedding_of_isReal hv (a : K)) : ℂ) ^ 2 := by
    rw [hz,← Complex.ofReal_pow,Real.sq_sqrt hpos,embedding_of_isReal_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> simp [h]

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma arch_unramified [Algebra K L] (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (m : Modulus K) (hm : m.infinitePart = Set.univ)
    (a : Kˣ) (ha : a ∈ nthPowerOneMod n m)
    (x : L) (hx : x ^ n = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K ({x} : Set L) = ⊤)
    (v : InfinitePlace K) : v.IsUnramifiedIn L := by
  intro w _
  by_contra h
  have hram : w.IsRamified K := h
  let u := w.comap (algebraMap K L)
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
    exact (root_real hn hζ m hm a ha u hram.isReal (w.embedding x) (by
      rw [← map_pow,hx]
      exact DFunLike.congr_fun hram.comap_embedding.symm _)).symm
  exact hram.ne_conjugate (w₁ := w) (congrArg AlgHom.toRingHom he)

end NumberField.NFExist
