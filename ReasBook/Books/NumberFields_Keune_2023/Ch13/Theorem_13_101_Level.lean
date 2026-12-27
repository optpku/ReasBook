/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_101_Density
public import NumberFields_Keune_2023.Ch13.Proposition_13_99
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Finite
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors Topology
open IsDedekindDomain Filter
namespace NumberField.NFBound
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]
open Modulus

def subgroup (M : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Subgroup (DirichletChar K M) where
  carrier := {χ | ∀ a : (M.induce L).coprimeSubgroup,
    χ (RayClassGroup.mk M (M.normHom L a)) = 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro χ ψ hχ hψ a
    rw [MonoidHom.mul_apply,hχ a,hψ a,one_mul]
  inv_mem' := by
    intro χ hχ a
    rw [MonoidHom.inv_apply,hχ a,inv_one]

lemma finite_level (M : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Finite (subgroup M L) := by
  letI : Finite M.RayClassGroup := NFRay.finite_ray M
  letI : Finite (DirichletChar K M) := inferInstance
  infer_instance

set_option maxHeartbeats 1400000 in
lemma contract (M : Modulus K) (q : Ideal (𝓞 L)) (hq : q.IsMaximal)
    (hf : absoluteResidueDegree L q = 1) (hn : ¬ q ∣ (M.induce L).finitePart) :
    q.under (𝓞 K) ∈ trivialPrimes (subgroup M L) := by
  let p := q.under (𝓞 K)
  have hp : p.IsMaximal := (Ideal.comap_isPrime _ q).isMaximal
    (Ideal.IsIntegral.comap_ne_bot (𝓞 K) (NeZero.ne q))
  have hc : IsCoprime q (M.induce L).finitePart := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra h
    apply hn
    exact Ideal.dvd_iff_le.mpr (le_sup_right.trans (hq.eq_of_le h le_sup_left).ge)
  let a : (M.induce L).coprimeSubgroup :=
    ⟨_,coeIdeal_mem_coprime_of_isCoprime _ q (NeZero.ne q) hc⟩
  refine ⟨hp,fun χ hχ => ⟨M.normHom L a, ?_, hχ a⟩⟩
  letI : q.LiesOver p := ⟨rfl⟩
  change ((relNorm K L) (Units.mk0 (q : FractionalIdeal (𝓞 L)⁰ L)
    (by simpa using NeZero.ne q)) : FractionalIdeal (𝓞 K)⁰ K) =
    (p : FractionalIdeal (𝓞 K)⁰ K)
  rw [relNorm_coeIdeal K L q (NeZero.ne q), Ideal.relNorm_eq_pow_of_isMaximal q p,
    degree_one K q hf,pow_one]

set_option maxHeartbeats 1400000 in
lemma bound (M : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Nat.card (subgroup M L) ≤ Module.finrank K L := by
  letI := finite_level M L
  obtain ⟨δ,hd⟩ := exists_hasDirichletDensity_trivialPrimes (subgroup M L)
  have hu := hasDirichletDensity_le_inv_card_trivialPrimes (subgroup M L) hd
  let B := {q : Ideal (𝓞 L) | q.IsMaximal ∧ q ∣ (M.induce L).finitePart}
  have hb : B.Finite := by
    apply ((Ideal.finite_factors (M.induce L).finitePart_ne_bot).image
      HeightOneSpectrum.asIdeal).subset
    intro q h
    letI := h.1
    exact ⟨⟨q,h.1.isPrime,NeZero.ne q⟩, h.2, rfl⟩
  have hl := lower _ hd B hb (fun _ h => h.1)
    (fun q hq hf hn => contract M q hq hf (fun h => hn ⟨hq,h⟩))
  have ht := hl.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast Nat.card_pos),one_mul] at ht
  exact_mod_cast ht

end NumberField.NFBound
