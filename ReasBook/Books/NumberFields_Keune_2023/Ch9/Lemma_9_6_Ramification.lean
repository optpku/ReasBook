/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import NumberFields_Keune_2023.Ch1.Exercise_1_129_QuadraticField

@[expose] public section

noncomputable section

universe u

namespace NumberField

/-- `K` has no ramified prime other than `2`: every prime `p ≠ 2` is unramified in `𝓞 K`, i.e.
`Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})` holds. -/
def CountNotUnramifiedIn (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})

/-- The unfolding of `CountNotUnramifiedIn`: `K` has no ramified prime other than `2` exactly when
every prime `p ≠ 2` gives an unramified ideal `Ideal.span {(p : ℤ)}` of `𝓞 K`. -/
theorem countNotUnramifiedIn_iff_span (K : Type u) [Field K] [NumberField K] :
    CountNotUnramifiedIn K ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
  Iff.rfl

end NumberField

namespace ConductorDiscriminant

/-- The discriminant of the concrete quadratic field `ℚ(√m)` attached to a squarefree integer
`m ≠ 1`, namely `NumberField.discr (QuadraticField m)`. -/
noncomputable def conductorDiscriminant (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] : ℤ :=
  NumberField.discr (QuadraticField m)

theorem conductorDiscriminant_eq_of_algEquiv {K : Type u} [Field K] [NumberField K] {m : ℤ}
    [Fact (Squarefree m)] [Fact (m ≠ 1)] (e : K ≃ₐ[ℚ] QuadraticField m) :
    NumberField.discr K = conductorDiscriminant m :=
  NumberField.discr_eq_discr_of_algEquiv K e

end ConductorDiscriminant

set_option backward.isDefEq.respectTransparency false

open scoped NumberField

namespace NFQuad

set_option maxHeartbeats 1600000 in
open scoped Classical in
private lemma quadratic_aut_pair (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    ∃ σ : Gal(K/ℚ), σ ≠ 1 ∧ σ * σ = 1 ∧
      (Finset.univ : Finset (Gal(K/ℚ))) = {1, σ} := by
  classical
  letI : IsGalois ℚ K := inferInstance
  have hdim : Module.finrank ℚ K = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hcard : Fintype.card (Gal(K/ℚ)) = 2 := by
    simpa only [Nat.card_eq_fintype_card, hdim] using
      (IsGalois.card_aut_eq_finrank ℚ K)
  have hex : ∃ σ : Gal(K/ℚ), σ ≠ 1 := by
    by_contra! h
    have hu : (Finset.univ : Finset (Gal(K/ℚ))) = {1} := by
      ext τ
      simp [h τ]
    have hc := congrArg Finset.card hu
    simp [hcard] at hc
  obtain ⟨σ, hσ⟩ := hex
  have hu : (Finset.univ : Finset (Gal(K/ℚ))) = {1, σ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard, Ne.symm hσ]
  have hsq : σ * σ = 1 := by
    have hm : σ * σ ∈ (Finset.univ : Finset (Gal(K/ℚ))) :=
      Finset.mem_univ _
    rw [hu, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · exact (hσ (mul_left_cancel (h.trans (mul_one σ).symm))).elim
  exact ⟨σ, hσ, hsq, hu⟩

set_option maxHeartbeats 1600000 in
open scoped Classical in
private lemma quadratic_trace_sum (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K]
    (σ : Gal(K/ℚ)) (hσ : σ ≠ 1)
    (hu : (Finset.univ : Finset (Gal(K/ℚ))) = {1, σ})
    (x : K) :
    algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x := by
  classical
  letI : IsGalois ℚ K := inferInstance
  rw [_root_.trace_eq_sum_automorphisms, hu]
  simp [Ne.symm hσ]

set_option maxHeartbeats 1600000 in
open scoped Classical in
private lemma quadratic_discr_det (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K]
    (σ : Gal(K/ℚ)) (hσ : σ ≠ 1)
    (hu : (Finset.univ : Finset (Gal(K/ℚ))) = {1, σ})
    (c : Module.Basis (Fin 2) ℚ K) :
    (c 0 * σ (c 1) - c 1 * σ (c 0)) ^ 2 =
      algebraMap ℚ K (Algebra.discr ℚ c) := by
  have ht (x : K) : algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x :=
    quadratic_trace_sum K σ hσ hu x
  rw [Algebra.discr_def, Matrix.det_fin_two]
  change (c 0 * σ (c 1) - c 1 * σ (c 0)) ^ 2 =
    algebraMap ℚ K
      (Algebra.trace ℚ K (c 0 * c 0) * Algebra.trace ℚ K (c 1 * c 1) -
       Algebra.trace ℚ K (c 0 * c 1) * Algebra.trace ℚ K (c 1 * c 0))
  simp only [map_sub, map_mul, ht]
  ring

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma disc_det (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    ∃ (σ : Gal(K/ℚ)) (b : Module.Basis (Fin 2) ℤ (𝓞 K)),
      σ * σ = 1 ∧
      ((b 0 : K) * σ (b 1 : K) - (b 1 : K) * σ (b 0 : K)) ^ 2 =
        (NumberField.discr K : K) := by
  classical
  obtain ⟨σ, hσ, hsq, hu⟩ := quadratic_aut_pair K
  have hdim : Module.finrank ℚ K = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  let e := Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis (NumberField.integralBasis K)).symm.trans hdim)
  let b : Module.Basis (Fin 2) ℤ (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).reindex e
  let c : Module.Basis (Fin 2) ℚ K :=
    (NumberField.integralBasis K).reindex e
  have hbc (i : Fin 2) : c i = (b i : K) := by
    simp [c, b, NumberField.integralBasis]
  have hdZ : Algebra.discr ℤ b = NumberField.discr K :=
    NumberField.discr_eq_discr K b
  have hdQ : Algebra.discr ℚ c = (Algebra.discr ℤ b : ℚ) := by
    rw [hdZ, NumberField.coe_discr]
    dsimp only [c]
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
  refine ⟨σ, b, hsq, ?_⟩
  calc
    ((b 0 : K) * σ (b 1 : K) - (b 1 : K) * σ (b 0 : K)) ^ 2 =
        (c 0 * σ (c 1) - c 1 * σ (c 0)) ^ 2 := by
          rw [hbc, hbc]
    _ = algebraMap ℚ K (Algebra.discr ℚ c) :=
      quadratic_discr_det K σ hσ hu c
    _ = (NumberField.discr K : K) := by
      rw [hdQ, hdZ]
      simp

end NFQuad

open scoped NumberField

namespace NFQuad

private lemma det_ring (F : Type*) [Field F]
    (u v s t : F) (a b c d : ℤ) :
    ((a : F) * u + (b : F) * v) *
        ((c : F) * s + (d : F) * t) -
      ((c : F) * u + (d : F) * v) *
        ((a : F) * s + (b : F) * t) =
    ((a * d - b * c : ℤ) : F) * (u * t - v * s) := by
  push_cast
  ring

private lemma basis_expansion (K : Type*) [Field K] [NumberField K]
    (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (y : 𝓞 K) :
    ∃ a c : ℤ, (y : K) = (a : K) * (b 0 : K) + (c : K) * (b 1 : K) := by
  refine ⟨b.repr y 0, b.repr y 1, ?_⟩
  have h := b.sum_repr y
  rw [Fin.sum_univ_two, zsmul_eq_mul, zsmul_eq_mul] at h
  have h' := congrArg (algebraMap (𝓞 K) K) h.symm
  simpa only [map_add, map_mul, map_intCast] using h'

private lemma det_expansion (K : Type*) [Field K] [NumberField K]
    (σ : Gal(K/ℚ)) (u v y x : K) (a b c d : ℤ)
    (hy : y = (a : K) * u + (b : K) * v)
    (hx : x = (c : K) * u + (d : K) * v) :
    y * σ x - x * σ y =
      ((a * d - b * c : ℤ) : K) * (u * σ v - v * σ u) := by
  rw [hy, hx]
  simp only [map_add, map_mul, map_intCast]
  exact det_ring K u v (σ u) (σ v) a b c d

set_option maxHeartbeats 1600000 in
lemma not16 (K : Type*) [Field K] [NumberField K]
    (σ : Gal(K/ℚ)) (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (δ : K)
    (hδ : δ = (b 0 : K) * σ (b 1 : K) - (b 1 : K) * σ (b 0 : K))
    (ha : σ δ = -δ)
    (hd : δ ^ 2 = (NumberField.discr K : K)) :
    ¬ (16 : ℤ) ∣ NumberField.discr K := by
  rintro ⟨m, hm⟩
  have hδne : δ ≠ 0 := by
    have hn : (NumberField.discr K : K) ≠ 0 := by
      exact_mod_cast NumberField.discr_ne_zero K
    intro he
    apply hn
    rw [← hd, he]
    norm_num
  let x : K := δ / 4
  have hx2 : x ^ 2 = (m : K) := by
    dsimp [x]
    rw [div_pow, hd, hm]
    push_cast
    ring
  have hxint : IsIntegral ℤ x := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C m, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub_C
      norm_num
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hx2]; simp
  let xO : 𝓞 K := ⟨x, hxint⟩
  obtain ⟨a, a', h1⟩ := basis_expansion K b (1 : 𝓞 K)
  obtain ⟨c, c', hx⟩ := basis_expansion K b xO
  change (1 : K) = (a : K) * (b 0 : K) + (a' : K) * (b 1 : K) at h1
  change x = (c : K) * (b 0 : K) + (c' : K) * (b 1 : K) at hx
  let z : ℤ := a * c' - a' * c
  have he : (1 : K) * σ x - x * σ 1 = (z : K) * δ := by
    rw [hδ]
    exact det_expansion K σ (b 0 : K) (b 1 : K) 1 x a a' c c' h1 hx
  have hsx : σ x = -δ / 4 := by
    have hfour : σ (4 : K) = 4 := by simpa only [Nat.cast_ofNat] using map_natCast σ 4
    unfold x
    rw [map_div₀, ha, hfour]
  rw [one_mul, map_one, mul_one, hsx] at he
  change -δ / 4 - δ / 4 = (z : K) * δ at he
  have hprod : ((2 : K) * (z : K) + 1) * δ = 0 := by
    linear_combination -2 * he
  have hzK : (2 : K) * (z : K) + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_right hδne
  have hz : (2 : ℤ) * z + 1 = 0 := by
    exact_mod_cast hzK
  omega

end NFQuad

namespace NFQuad

open NumberField NumberField.InfinitePlace

private lemma int_pos_iff_sign_eq_one (z : ℤ) :
    0 < z ↔ z.sign = 1 := by
  cases z with
  | ofNat n =>
    cases n <;> simp [Int.sign]
  | negSucc n =>
    simp [Int.sign]

set_option maxHeartbeats 1600000 in
lemma real_iff (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    IsTotallyReal K ↔ 0 < NumberField.discr K := by
  have hsig : nrRealPlaces K + 2 * nrComplexPlaces K =
      Module.finrank ℚ K := by
    apply card_add_two_mul_card_eq_rank
  have hdeg : Module.finrank ℚ K = 2 := by
    apply Algebra.IsQuadraticExtension.finrank_eq_two
  have hc : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by
    omega
  rw [← nrComplexPlaces_eq_zero_iff, int_pos_iff_sign_eq_one,
    NumberField.sign_discr]
  rcases hc with hc | hc <;> norm_num [hc]

end NFQuad

namespace NFQuad

open Polynomial

set_option maxHeartbeats 1600000 in
lemma iso_of_sqrt (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (m : ℤ) (hm : Squarefree m)
    (hm1 : m ≠ 1) (x : K) (hx : x ^ 2 = (m : K)) :
    Nonempty (K ≃ₐ[ℚ] AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
  let f : ℚ[X] := X ^ 2 - C (m : ℚ)
  have hirr : Irreducible f :=
    QuadraticField.irreducible_X_sq_sub_C m hm hm1
  letI : Fact (Irreducible f) := ⟨hirr⟩
  let pb : PowerBasis ℚ (AdjoinRoot f) := AdjoinRoot.powerBasis hirr.ne_zero
  letI : Module.Finite ℚ (AdjoinRoot f) := Module.Finite.of_basis pb.basis
  have hroot : f.eval₂ (Algebra.ofId ℚ K) x = 0 := by
    unfold f
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hx]; simp
  let φ : AdjoinRoot f →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom (p := f) (Algebra.ofId ℚ K) x hroot
  have hdim : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ K := by
    calc
      Module.finrank ℚ (AdjoinRoot f) = pb.dim := pb.finrank
      _ = f.natDegree := rfl
      _ = 2 := by unfold f; compute_degree!
      _ = Module.finrank ℚ K := by
        symm
        apply Algebra.IsQuadraticExtension.finrank_eq_two
  have hinj : Function.Injective φ.toLinearMap := φ.injective
  have hsurj : Function.Surjective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

end NFQuad

namespace NFQuad
open NumberField

set_option maxHeartbeats 1600000 in
lemma possibilities (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (h : CountNotUnramifiedIn K)
    (h16 : ¬ (16 : ℤ) ∣ discr K) (h4 : discr K ≠ 4) :
    discr K = 8 ∨ discr K = -4 ∨ discr K = -8 := by
  have hbig : 2 < |discr K| := abs_discr_gt_two (K := K)
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  let N := (discr K).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  have hu : ∀ {q : ℕ}, q.Prime → q ∣ N → q = 2 := by
    intro q hq hqd
    by_contra hne
    apply (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hq)).mpr
      (h q hq hne)
    exact Int.dvd_natAbs.mp (by exact_mod_cast (show q ∣ (discr K).natAbs from hqd))
  let d := N.primeFactorsList.length
  have he : N = 2 ^ d := Nat.eq_prime_pow_of_unique_prime_dvd hN hu
  have hd : d < 4 := by
    by_contra! hh
    have hdiv : 16 ∣ N := by rw [he]; exact pow_dvd_pow 2 hh
    exact h16 (Int.dvd_natAbs.mp (by exact_mod_cast
      (show 16 ∣ (discr K).natAbs from hdiv)))
  have hval : |discr K| = (2:ℤ)^d := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast he
  have hab : |discr K| = 4 ∨ |discr K| = 8 := by
    interval_cases d <;> norm_num at hval <;> omega
  rcases le_total 0 (discr K) with ht|ht
  · rw [abs_of_nonneg ht] at hab
    omega
  · rw [abs_of_nonpos ht] at hab
    omega
end NFQuad
