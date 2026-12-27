/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_176_Different
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

@[expose] public noncomputable section
namespace NFCDF
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal Module
open scoped NumberField IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {L : Type*} [Field L] [NumberField L] {n d : ℕ} [NeZero n] [NeZero d]

attribute [local instance] FractionRing.liftAlgebra in
lemma tower_span (F : IntermediateField ℚ L) (x : 𝓞 F) :
    absNorm (span ({algebraMap (𝓞 F) (𝓞 L) x} : Set (𝓞 L))) =
    (absNorm (span ({x} : Set (𝓞 F)))) ^ finrank F L := by
  rw [← Set.image_singleton,← Ideal.map_span,Ideal.absNorm_algebraMap]
  congr 1
  apply Algebra.finrank_eq_of_equiv_equiv (FractionRing.algEquiv (𝓞 F) F).toRingEquiv
      (FractionRing.algEquiv (𝓞 L) L).toRingEquiv
  ext
  exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv (𝓞 F) F)
    (FractionRing.algEquiv (𝓞 L) L) _

lemma cyclo_span {t : L} (ht : IsPrimitiveRoot t d) :
    ∃ μ : ℚ⟮t⟯, ∃ (_ : IsCyclotomicExtension {d} ℚ ℚ⟮t⟯), ∃ (hμ : IsPrimitiveRoot μ d),
      absNorm (span {ht.toInteger-1}) = absNorm (span {hμ.toInteger-1}) ^ finrank ℚ⟮t⟯ L := by
  let μ := IntermediateField.AdjoinSimple.gen ℚ t
  have hμ : IsPrimitiveRoot μ d := IsPrimitiveRoot.coe_submonoidClass_iff.mp ht
  refine ⟨μ,ht.intermediateField_adjoin_isCyclotomicExtension ℚ,hμ,?_⟩
  rw [← tower_span,map_sub,map_one]
  rfl

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma weight_span [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ n) (σ : Gal(L/ℚ)) (hs : σ ≠ 1)
    (ht : IsPrimitiveRoot (σ ζ / ζ) d) :
    weight hζ.toInteger σ = absNorm (span {ht.toInteger - 1}) := by
  rw [weight,if_neg hs]
  have he : hζ.toInteger - σ • hζ.toInteger = (-hζ.toInteger) * (ht.toInteger - 1) := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_sub,map_mul,map_neg,map_sub,map_one]
    change ζ - σ ζ = -ζ * (σ ζ / ζ - 1)
    have hn := hζ.ne_zero (NeZero.ne n)
    field_simp
    ring
  rw [he,← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr
    (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).neg,Ideal.top_mul]

lemma pure_norm {t : L} {p k : ℕ} [hp : Fact p.Prime]
    (ht : IsPrimitiveRoot t (p ^ (k + 1))) :
    absNorm (span {ht.toInteger-1}) = p ^ finrank ℚ⟮t⟯ L := by
  obtain ⟨μ,hc,hμ,he⟩ := cyclo_span ht
  haveI := hc
  rw [he,absNorm_span_zeta_sub_one p k hμ]

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma no_factor {t : L} (ht : IsPrimitiveRoot t d) (hd : 1 < d)
    {p : ℕ} (hp : p.Prime) (hne : ¬ ∃ i : ℕ, d = p^i) :
    (absNorm (span {ht.toInteger-1})).factorization p = 0 := by
  by_cases h : ∃ q : ℕ, q.Prime ∧ ∃ j : ℕ, d = q^j
  · obtain ⟨q,hq,j,rfl⟩ := h
    cases j with
    | zero => simp at hd
    | succ k =>
      haveI : Fact q.Prime := ⟨hq⟩
      have hqp : q ≠ p := fun e => hne ⟨k+1,by rw [e]⟩
      rw [pure_norm ht]
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun e => hqp (Nat.prime_dvd_prime_iff_eq hp hq |>.mp (hp.dvd_of_dvd_pow e)).symm
  obtain ⟨μ,hc,hμ,he⟩ := cyclo_span ht
  haveI := hc
  have hh : 2 < d := by
    by_contra he
    exact h ⟨2,Nat.prime_two,1,by omega⟩
  rw [he,Ideal.absNorm_span_singleton,hμ.norm_toInteger_sub_one_eq_one hh
    (fun {q} hq k e => h ⟨q,hq,k,e.symm⟩)]
  simp
end NFCDF
