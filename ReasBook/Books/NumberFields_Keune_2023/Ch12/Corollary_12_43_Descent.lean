/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_IdealsAvoiding
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public noncomputable section
open scoped IsMulCommutative Pointwise nonZeroDivisors NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
universe u
namespace FractionalIdeal.NFSup
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]

set_option maxHeartbeats 1300000 in
lemma above (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (v : HeightOneSpectrum (𝓞 K)) : ∃ q : HeightOneSpectrum (𝓞 L), under (𝓞 K) q = v := by
  haveI := v.isMaximal
  obtain ⟨Q,hQ,h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  have h0 : Q ≠ ⊥ := by
    apply ne_bot_of_le_ne_bot (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 L) v.ne_bot)
    exact Ideal.map_le_iff_le_comap.mpr h.over.le
  exact ⟨⟨Q,hQ.isPrime,h0⟩,HeightOneSpectrum.ext h.over.symm⟩

variable (P : Set (HeightOneSpectrum (𝓞 K)))

set_option maxHeartbeats 1300000 in
lemma unram_count (hP : ∀ p ∈ P, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (I : idealGroupSupportedOn K P) (q : HeightOneSpectrum (𝓞 L)) :
    count L q (baseExtensionToPrimesAbove L P I).val.val =
      count K (under (𝓞 K) q) I.val.val := by
  change count L q (extendedHom L (𝓞 L) I.val.val) = _
  rw [extension_count]
  by_cases h : under (𝓞 K) q ∈ P
  · have hr : q.asIdeal.LiesOver (under (𝓞 K) q).asIdeal := ⟨rfl⟩
    rw [(hP _ h).ramificationIdx_eq_one hr,Nat.cast_one,one_mul]
  · rw [I.property _ h,mul_zero]

set_option maxHeartbeats 1300000 in
lemma descend (hP : ∀ p ∈ P, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (J : idealGroupSupportedAbove L P) (hJ : ∀ g : Gal(L/K),g • J = J) :
    ∃ I : idealGroupSupportedOn K P, baseExtensionToPrimesAbove L P I = J := by
  classical
  choose s hs using above (K := K) L
  let c := (countEquiv L J.val).toAdd
  let d := c.comapDomain s (Function.LeftInverse.injective hs).injOn
  let I := (countEquiv K).symm (Multiplicative.ofAdd d)
  have hi (v) : count K v I.val = count L (s v) J.val.val := by
    rw [← countEquiv_apply]
    simp only [I,MulEquiv.apply_symm_apply,toAdd_ofAdd,d,Finsupp.comapDomain_apply]
    rfl
  have hI : I ∈ idealGroupSupportedOn K P := by
    intro v hv
    rw [hi]; apply J.property
    rw [mem_numberFieldPrimesAbove,hs]; exact hv
  refine ⟨⟨I,hI⟩,Subtype.ext (count_ext fun q => ?_)⟩
  rw [unram_count P hP]
  let v := under (𝓞 K) q
  haveI : (s v).asIdeal.LiesOver v.asIdeal := ⟨congrArg asIdeal (hs v).symm⟩
  haveI : q.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal (s v).asIdeal q.asIdeal Gal(L/K)
  have e : g • s v = q := HeightOneSpectrum.ext hg
  have he := act_count g (s v) J.val
  rw [e,show g • J.val = J.val from congrArg Subtype.val (hJ g)] at he
  exact (hi v).trans he.symm

end FractionalIdeal.NFSup
