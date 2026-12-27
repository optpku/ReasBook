/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Euler
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.ExistsRamified

@[expose] public noncomputable section
namespace NFQuarter
open NumberField
open scoped NumberField nonZeroDivisors Pointwise
set_option backward.isDefEq.respectTransparency false
variable (K : Type*) [Field K] [NumberField K]

abbrev ratp (p : ℕ) := Ideal.span ({(p:ℤ)} : Set ℤ)
lemma ratp_ne {p : ℕ} (hp : p.Prime) : ratp p ≠ ⊥ := by
  simp [ratp, hp.ne_zero]

lemma ratp_max {p : ℕ} (hp : p.Prime) : (ratp p).IsMaximal := by
  have h0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact ((Ideal.span_singleton_prime h0).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal (ratp_ne hp)

def basePrime (q : PrimeI K) : Nat.Primes := by
  let Q := q.val.val
  haveI hQ : Q.IsMaximal := q.property
  have hp0 : Q.under ℤ ≠ ⊥ := by
    intro h
    haveI : Q.LiesOver (⊥ : Ideal ℤ) := h ▸ (inferInstance : Q.LiesOver (Q.under ℤ))
    exact (NeZero.ne Q) (Ideal.eq_bot_of_liesOver_bot ℤ Q)
  exact ⟨Ideal.absNorm (Q.under ℤ),
    (Int.prime_absNorm _).mpr (Ideal.prime_of_isPrime hp0 inferInstance)⟩

set_option maxHeartbeats 1200000 in
lemma fibre_iff (q : PrimeI K) (p : Nat.Primes) :
    basePrime K q = p ↔ q.val.val.LiesOver (ratp p) := by
  constructor
  · intro he
    constructor
    rw [← he]
    exact Int.ideal_span_absNorm_eq_self _
  · intro h
    apply Subtype.ext
    change Ideal.absNorm (q.val.val.under ℤ) = p.val
    rw [← q.val.val.over_def (ratp p)]
    simp [ratp,Ideal.absNorm_span_singleton]

abbrev fibre (p : Nat.Primes) := (basePrime K) ⁻¹' ({p} : Set Nat.Primes)

def fibreEquiv (p : Nat.Primes) :
    ↥(fibre K p) ≃ ↥((ratp p).primesOver (𝓞 K)) where
  toFun q := ⟨q.val.val.val,q.val.property.isPrime,(fibre_iff K _ p).mp q.property⟩
  invFun q := by
    letI : q.val.LiesOver (ratp p) := q.property.2
    have hn := Ideal.ne_bot_of_liesOver_of_ne_bot (ratp_ne p.property) q.val
    have hx : q.val ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hn
    exact ⟨⟨⟨q.val,hx⟩,q.property.1.isMaximal hn⟩,(fibre_iff K _ p).mpr q.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma regroup {X Y : Type*} (f : X → ℂ) (z : ℂ) (g : X → Y) (w : Y → ℂ)
    (hf : HasProd f z) (hfin : ∀ y : Y, Finite ↥(g ⁻¹' ({y} : Set Y))) (he : ∀ y, w y = ∏' x : g ⁻¹' ({y} : Set Y), f x.val) :
    HasProd w z := by
  apply (((Equiv.sigmaFiberEquiv g).hasProd_iff).mpr hf).sigma
  intro y
  rw [he]
  haveI := hfin y
  have ht : Multipliable (fun x : g ⁻¹' ({y} : Set Y) => f x.val) := Multipliable.of_finite
  exact ht.hasProd

variable [IsGalois ℚ K]
set_option maxHeartbeats 1200000 in
lemma grouped (s : ℝ) (hs : 1 < s) :
    HasProd (fun p : Nat.Primes =>
      ((1 - ((p.val ^ ((ratp p).inertiaDegIn (𝓞 K)):ℕ):ℂ)^(-(s:ℂ)))⁻¹)^
        ((ratp p).primesOver (𝓞 K)).ncard) (dedekindZeta K s) := by
  classical
  refine regroup _ _ (basePrime K) _ (zeta_prod K s hs) ?_ ?_
  · intro p
    letI : Fintype ↥((ratp p).primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver _).fintype
    exact Finite.of_equiv _ (fibreEquiv K p).symm
  intro p
  haveI := ratp_max p.property
  let F := fibreEquiv K p
  letI : Fintype ↥((ratp p).primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver _).fintype
  letI : Fintype ↥(fibre K p) := Fintype.ofEquiv _ F.symm
  rw [tprod_fintype,← Set.fintypeCard_eq_ncard,← Fintype.card_congr F,
    ← Finset.card_univ,← Finset.prod_const]
  refine Finset.prod_congr rfl fun q _ => ?_
  let Q := q.val.val.val
  haveI : Q.IsMaximal := q.val.property
  haveI : Q.LiesOver (ratp p) := (fibre_iff K _ p).mp q.property
  have hn : Ideal.absNorm Q = p.val ^ ((ratp p).inertiaDegIn (𝓞 K)) := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg (p := ratp p) (P := Q) (G := Gal(K/ℚ)),
        ← Ideal.absNorm_pow_inertiaDeg (ratp p) Q]
    simp [ratp,Ideal.absNorm_span_singleton]
  rw [← hn]
end NFQuarter
