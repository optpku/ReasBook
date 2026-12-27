/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_64_Positive

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFWeber
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false

open IntermediateField
variable {K V : Type} [Field K] [Field V] [NumberField K] [NumberField V]
  [Algebra K V] [FiniteDimensional K V] [IsAbelianGalois ℚ K] [IsAbelianGalois ℚ V]

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma realize (m : Modulus ℚ) (hm : m.IsArtinMapFor K (full ℚ K))
    {x : V} (hx : IsPrimitiveRoot x m.finitePart.absNorm) (σ : Gal(V/ℚ)) :
    ∃ (a : ℕ) (ha : a ≠ 0), σ x = x ^ a ∧
      AlgEquiv.restrictNormalHom K σ =
        full ℚ K (toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha))) := by
  let n := m.finitePart.absNorm
  letI : NeZero n := ⟨(Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr m.finitePart_ne_bot)).ne'⟩
  let A := ℚ⟮x⟯
  letI := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  letI := IsCyclotomicExtension.isAbelianGalois {n} ℚ A
  let S : Submonoid Gal(V/ℚ) := {
    carrier := {τ | ∃ (a : ℕ) (ha : a ≠ 0), τ x = x ^ a ∧
      AlgEquiv.restrictNormalHom K τ =
        full ℚ K (toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha)))}
    one_mem' := by refine ⟨1,one_ne_zero,by simp,?_⟩; simp
    mul_mem' := by
      rintro γ δ ⟨a,ha,ha',hγ⟩ ⟨b,hb,hb',hδ⟩
      refine ⟨a*b,mul_ne_zero ha hb,?_,?_⟩
      · rw [AlgEquiv.mul_apply,hb',map_pow,ha',pow_mul]
      · rw [map_mul,hγ,hδ,← map_mul,← map_mul]
        congr 2
        apply Units.ext
        simp }
  obtain ⟨H,hH⟩ := finite_closed S
  obtain ⟨c,hc⟩ := ramified_level ℚ V
  let d := c ⊔ m
  obtain ⟨I,hI⟩ := full_surj d (enlarge le_sup_left hc) σ
  have hi : I.val ∈ H.comap (full ℚ V) := by
    apply fractionalIdeal_mem_of_prime_factors
    intro p hp
    have hd : ¬ p.asIdeal ∣ d.finitePart := fun h =>
      hp (I.property p ((finiteExponent_pos_iff_dvd d p).mpr h))
    have hv : Algebra.IsUnramifiedIn (𝓞 V) p.asIdeal :=
      of_not_not fun h => hd (enlarge (show c ≤ d from le_sup_left) hc p h)
    have hk : Algebra.IsUnramifiedIn (𝓞 K) p.asIdeal :=
      of_not_not fun h => hd (enlarge (show m ≤ d from le_sup_right) hm.1.1 p h)
    have hn : (n : 𝓞 ℚ) ∉ p.asIdeal := by
      intro h
      apply hd
      apply dvd_trans _ (show m ≤ d from le_sup_right).1
      rw [Ideal.dvd_iff_le]
      have hspan : Ideal.span {(n : 𝓞 ℚ)} = m.finitePart := span_norm m.finitePart m.finitePart_ne_bot
      exact hspan ▸ (Ideal.span_singleton_le_iff_mem _).mpr h
    have ha : Algebra.IsUnramifiedIn (𝓞 A) p.asIdeal := NFCyclo.unramified (NeZero.ne n) p hn
    have hpos : p.asIdeal.absNorm ≠ 0 := (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr p.ne_bot)).ne'
    apply (hH _).mpr
    refine ⟨_,hpos,root_action hx p hn _ (down p ha hv),?_⟩
    exact (down p hk hv).trans (congrArg (full ℚ K) (principal p hpos))
  exact (hH σ).mp (hI ▸ (show full ℚ V I.val ∈ H from hi))
end NumberField.NFWeber
