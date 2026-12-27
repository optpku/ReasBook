/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_38
public import NumberFields_Keune_2023.Ch14.Proposition_14_42_Canonical
public import NumberFields_Keune_2023.Ch13.Definition_13_108
public import NumberFields_Keune_2023.Ch10.Theorem_10_112
public import NumberFields_Keune_2023.Ch10.Remark_10_116

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFChange NFSKummer ArtinAtModulus
open scoped Pointwise
variable [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 2000000 in
lemma root_fixed {F E : Type u} [Field F] [Field E] [Algebra K F] [Algebra K E]
    [Algebra F E] [IsScalarTower K F E] (hn : 0 < n)
    (hζ : (primitiveRoots n K).Nonempty) {x : E} {y : F} (hy : y ≠ 0)
    (he : x ^ n = algebraMap F E y ^ n) (σ : Gal(E/F)) : σ x = x := by
  let b := algebraMap F E y
  have hb := (map_ne_zero (algebraMap F E)).mpr hy
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := hζ
  have hp := (mem_primitiveRoots hn).mp hζ
  have hxy : (x/b)^n = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hb)]
  obtain ⟨j,_,hj⟩ := (hp.map_of_injective (algebraMap K E).injective).eq_pow_of_pow_eq_one hxy
  have hd : x = algebraMap K E (ζ ^ j) * algebraMap F E y := by
    rw [map_pow,hj,div_mul_cancel₀ _ hb]
  rw [hd,IsScalarTower.algebraMap_apply K F E,map_mul,σ.commutes,σ.commutes]

set_option maxHeartbeats 2000000 in
lemma decomposition_bot (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (a : Kˣ) (x : L) (hx : x ^ n = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K ({x} : Set L) = ⊤)
    (p : HeightOneSpectrum (𝓞 K)) (z : (p.adicCompletion K)ˣ)
    (hz : (z : p.adicCompletion K) ^ n = algebraMap K (p.adicCompletion K) (a : K))
    (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal] :
    MulAction.stabilizer Gal(L/K) q.asIdeal = ⊥ := by
  obtain ⟨A,hA,hB⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := L) p q
  obtain ⟨Φ,hΦ⟩ := HeightOneSpectrum.exists_galoisEquiv_decompositionGroup p q
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨σ,hσ⟩ := Φ.surjective ⟨g,hg⟩
  apply Subgroup.mem_bot.mpr
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hgen)
  intro y hy
  have hxy : y = x := hy
  subst y
  apply (algebraMap L (q.adicCompletion L)).injective
  have h := hΦ σ x
  rw [hσ] at h
  change algebraMap L (q.adicCompletion L) (g x) = algebraMap L (q.adicCompletion L) x
  refine h.trans (root_fixed hn hζ z.ne_zero ?_ σ)
  rw [← map_pow,hx,← map_pow,hz,← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

set_option maxHeartbeats 2000000 in
lemma split_of_root (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (a : Kˣ) (x : L) (hx : x ^ n = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K ({x} : Set L) = ⊤)
    (p : HeightOneSpectrum (𝓞 K)) (z : (p.adicCompletion K)ˣ)
    (hz : (z : p.adicCompletion K) ^ n = algebraMap K (p.adicCompletion K) (a : K)) :
    Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal ∧
      full K L (HeightOneSpectrum.primeIdealUnit K p) = 1 := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI := p.isMaximal
  have hst (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver p.asIdeal] :
      MulAction.stabilizer Gal(L/K) Q = ⊥ :=
    decomposition_bot hn hζ a x hx hgen p z hz
      ⟨Q,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q⟩
  have hu : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
    apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
    intro Q hQ hQp
    letI : Q.LiesOver p.asIdeal := hQp
    have hb : Q.inertia Gal(L/K) = ⊥ :=
      eq_bot_iff.mpr ((Ideal.inertia_le_stabilizer Q).trans (hst Q).le)
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(L/K),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal Q,hb]
    simp
  refine ⟨hu,?_⟩
  obtain ⟨q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  letI : Finite ((𝓞 L) ⧸ q.val) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.val)
  have hf := IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) q.val
  rw [hst q.val,Subgroup.mem_bot] at hf
  exact (abelianIdealArtinMap_apply_prime (GeneralizedArtinMap.fromFrobenius K L) p hu q).trans hf

end NumberField.NFExist
