/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Definition_8_69_Multiplicative
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Theorem 8.23 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology

namespace NumberField.Ideal

section Factorization

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private abbrev NonzeroIdeals := (Ideal R)⁰

private abbrev MaxIdeals := {p : NonzeroIdeals (R := R) // (p.1 : Ideal R).IsMaximal}

private def idealPowerProduct (S : Finset (MaxIdeals (R := R))) (n : S → ℕ) :
    NonzeroIdeals (R := R) :=
  ∏ p : S, p.1.1 ^ n p

private theorem normalizedFactors_idealPowerProduct (S : Finset (MaxIdeals (R := R))) (n : S → ℕ) :
    normalizedFactors ((idealPowerProduct S n : NonzeroIdeals (R := R)) : Ideal R) =
      ∑ p : S, n p • ({(p.1.1 : Ideal R)} : Multiset (Ideal R)) := by
  classical
  let m := ∑ p : S, n p • ({(p.1.1 : Ideal R)} : Multiset (Ideal R))
  have hm (p : Ideal R) (hp : p ∈ m) : Prime p := by
    have h : ∀ T : Finset S, p ∈ ∑ x ∈ T, n x • ({(x.1.1 : Ideal R)} : Multiset (Ideal R)) →
        ∃ x : S, p = x.1.1 := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | @insert x T hx ih =>
        rw [Finset.sum_insert hx, Multiset.mem_add]
        rintro (hp | hp)
        · rw [Multiset.nsmul_singleton, Multiset.mem_replicate] at hp
          exact ⟨x, hp.2⟩
        · exact ih hp
    obtain ⟨x, rfl⟩ := h univ hp
    exact Ideal.prime_of_isPrime (mem_nonZeroDivisors_iff_ne_zero.mp x.1.1.2) x.1.2.isPrime
  have hprod : m.prod = ((idealPowerProduct S n : NonzeroIdeals (R := R)) : Ideal R) := by
    simp only [m, idealPowerProduct, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
      Multiset.prod_sum, Multiset.prod_nsmul, Multiset.prod_singleton]
  rw [← hprod]
  exact normalizedFactors_prod_of_prime hm

private theorem count_normalizedFactors_idealPowerProduct
    (S : Finset (MaxIdeals (R := R))) (n : S → ℕ) (p : S) :
    (normalizedFactors ((idealPowerProduct S n : NonzeroIdeals (R := R)) : Ideal R)).count p.1.1.1 =
    n p := by
  classical
  rw [normalizedFactors_idealPowerProduct]
  have hc : ∀ T : Finset S,
      (∑ q ∈ T, n q • ({(q.1.1 : Ideal R)} : Multiset (Ideal R))).count p.1.1.1 =
        ∑ q ∈ T, n q * ({(q.1.1 : Ideal R)} : Multiset (Ideal R)).count p.1.1.1 := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert q T hq ih =>
      simp only [Finset.sum_insert hq, Multiset.count_add, Multiset.count_nsmul, ih]
  rw [hc univ, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have hne : (p.1.1 : Ideal R) ≠ q.1.1 := by
      intro he
      exact hqp (Subtype.ext (Subtype.ext (Subtype.ext he.symm)))
    simp [hne]
  · simp

private theorem idealPowerProduct_injective (S : Finset (MaxIdeals (R := R))) :
    Function.Injective (idealPowerProduct S) := by
  intro x y h
  funext p
  rw [← count_normalizedFactors_idealPowerProduct S x p,
    ← count_normalizedFactors_idealPowerProduct S y p, h]

private def idealsSupported (S : Finset (MaxIdeals (R := R))) :
    Set (NonzeroIdeals (R := R)) :=
  Set.range (idealPowerProduct S)

private theorem primeFactors_supported (I : NonzeroIdeals (R := R)) :
    ∃ S : Finset (MaxIdeals (R := R)), ∀ T : Finset (MaxIdeals (R := R)),
      S ⊆ T → I ∈ idealsSupported T := by
  classical
  let T₀ := (normalizedFactors (I : Ideal R)).toFinset
  let liftPrime (p : T₀) : MaxIdeals (R := R) :=
    let hp := prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)
    ⟨⟨p.1, mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero⟩,
      (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero⟩
  refine ⟨univ.image liftPrime, ?_⟩
  intro T hT
  refine ⟨(fun p => (normalizedFactors (I : Ideal R)).count p.1.1.1), ?_⟩
  apply Subtype.ext
  have hprod : (normalizedFactors (I : Ideal R)).prod = I.1 :=
    associated_iff_eq.mp (prod_normalizedFactors (mem_nonZeroDivisors_iff_ne_zero.mp I.2))
  let emb : MaxIdeals (R := R) ↪ Ideal R :=
    ⟨fun q => q.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  have hsub : T₀ ⊆ T.map emb := by
    intro p hp
    exact Finset.mem_map.mpr ⟨liftPrime ⟨p, hp⟩,
      hT (Finset.mem_image_of_mem liftPrime (Finset.mem_univ _)), rfl⟩
  calc
    _ = ∏ q : T, q.1.1.1 ^ (normalizedFactors (I : Ideal R)).count q.1.1.1 := by
      simp [idealPowerProduct, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    _ = ∏ q ∈ T.map emb, q ^ (normalizedFactors (I : Ideal R)).count q := by
      rw [Finset.prod_map, Finset.univ_eq_attach]
      exact Finset.prod_attach T (fun q : MaxIdeals (R := R) =>
        q.1.1 ^ (normalizedFactors (I : Ideal R)).count q.1.1)
    _ = _ := (Finset.prod_multiset_count_of_subset _ _ hsub).symm.trans hprod

end Factorization

section Euler

variable {K : Type*} [Field K] [NumberField K]

local notation "A" => NonzeroIdeals (R := 𝓞 K)
local notation "P" => MaxIdeals (R := 𝓞 K)

omit [NumberField K] in
private theorem map_idealPowerProduct {f : A → ℂ} (f1 : f 1 = 1)
    (fmul : ∀ {a b : A}, IsCoprime (a.1 : Ideal (𝓞 K)) b.1 → f (a * b) = f a * f b)
    (S : Finset P) (n : S → ℕ) :
    f (idealPowerProduct S n) = ∏ p : S, f (p.1.1 ^ n p) := by
  classical
  unfold idealPowerProduct
  suffices h : ∀ T : Finset S, f (∏ p ∈ T, p.1.1 ^ n p) = ∏ p ∈ T, f (p.1.1 ^ n p) by
    exact h univ
  intro T
  induction T using Finset.induction with
  | empty => simpa
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, fmul, ih]
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    refine IsCoprime.prod_right fun q hq => ?_
    have hpq : (p.1.1.1 : Ideal (𝓞 K)) ≠ q.1.1.1 := by
      intro he
      exact hp (Subtype.ext (Subtype.ext (Subtype.ext he)) ▸ hq)
    exact (Ideal.isCoprime_iff_sup_eq.mpr (p.1.2.coprime_of_ne q.1.2 hpq)).pow

private theorem primePower_injective (p : P) : Function.Injective (fun n : ℕ => p.1 ^ n) := by
  have hp1 := (p.2.ne_top : p.1.1 ≠ ⊤)
  have hn0 := Ideal.absNorm_pos_of_nonZeroDivisors p.1
  have hn1 := Ideal.absNorm_eq_one_iff.not.mpr hp1
  intro i j h
  apply Nat.pow_right_injective (show 1 < Ideal.absNorm p.1.1 by omega)
  simpa only [SubmonoidClass.coe_pow, map_pow] using
    congrArg (fun a : A => Ideal.absNorm a.1) h

private theorem tendsto_indicator_tsum {ι α : Type*} {l : Filter α} (f : ι → ℂ)
    (hf : Summable fun i => ‖f i‖) (S : α → Set ι)
    (hS : ∀ i, ∀ᶠ n in l, i ∈ S n) :
    Tendsto (fun n => ∑' i : S n, f i.1) l (𝓝 (∑' i, f i)) := by
  classical
  simp_rw [_root_.tsum_subtype]
  apply tendsto_tsum_of_dominated_convergence hf
  · intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS i] with n hn
    exact (Set.indicator_of_mem hn _).symm
  · exact Eventually.of_forall fun n i => by
      by_cases hi : i ∈ S n
      · simp [hi]
      · simp [hi]

private theorem primeProduct_finite {f : A → ℂ} (f1 : f 1 = 1)
    (fmul : ∀ {a b : A}, IsCoprime (a.1 : Ideal (𝓞 K)) b.1 → f (a * b) = f a * f b)
    (hs : Summable fun i => ‖f i‖) (S : Finset P) :
    (∑' a : idealsSupported S, f a.1) =
      ∏ p ∈ S, ∑' n : ℕ, f (p.1 ^ n) := by
  classical
  let e : (S → ℕ) ≃ idealsSupported S :=
    Equiv.ofInjective (idealPowerProduct S) (idealPowerProduct_injective S)
  have hEq : (∑' a : idealsSupported S, f a.1) =
      ∑' n : S → ℕ, ∏ p : S, f (p.1.1 ^ n p) := by
    exact (e.tsum_eq (fun a : idealsSupported S => f a.1)).symm.trans
      (tsum_congr (map_idealPowerProduct f1 fmul S))
  rw [hEq]
  let C (n : ℕ) := Fintype.piFinset (fun _ : S => Finset.range n)
  let F (k : S → ℕ) := ∏ p : S, f (p.1.1 ^ k p)
  have hFn : Summable fun k => ‖F k‖ :=
    (hs.comp_injective (idealPowerProduct_injective S)).congr
      (fun k => congrArg norm (map_idealPowerProduct f1 fmul S k))
  have hlim : Tendsto (fun n => ∑ k ∈ C n, F k) atTop (𝓝 (∑' k, F k)) := by
    have hCov (k : S → ℕ) : ∀ᶠ n : ℕ in atTop, k ∈ C n := by
      filter_upwards [eventually_gt_atTop ((univ : Finset S).sup k)] with n hn
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
      exact (Finset.le_sup (Finset.mem_univ i)).trans_lt hn
    have h := tendsto_indicator_tsum F hFn (fun n => (C n : Set (S → ℕ))) hCov
    refine h.congr' (Eventually.of_forall ?_)
    intro n
    exact Finset.tsum_subtype (C n) F
  have hlim' : Tendsto (fun n => ∑ k ∈ C n, F k) atTop
      (𝓝 (∏ p : S, ∑' k : ℕ, f (p.1.1 ^ k))) := by
    have hconv (p : S) : Tendsto (fun n => ∑ k ∈ Finset.range n, f (p.1.1 ^ k)) atTop
        (𝓝 (∑' k : ℕ, f (p.1.1 ^ k))) :=
      (hs.comp_injective (primePower_injective p.1)).of_norm.hasSum.tendsto_sum_nat
    have h := tendsto_finsetProd univ (fun p _ => hconv p)
    exact h.congr' (Eventually.of_forall fun n =>
      (Finset.sum_prod_piFinset (Finset.range n) (fun p : S => fun k => f (p.1.1 ^ k))).symm)
  refine (tendsto_nhds_unique hlim hlim').trans ?_
  rw [Finset.univ_eq_attach]
  exact Finset.prod_attach S (fun p : P => ∑' k : ℕ, f (p.1 ^ k))

private theorem idealEuler_hasProd {f : A → ℂ} (f1 : f 1 = 1)
    (fmul : ∀ {a b : A}, IsCoprime (a.1 : Ideal (𝓞 K)) b.1 → f (a * b) = f a * f b)
    (hs : Summable fun i => ‖f i‖) :
    HasProd (fun p : P => ∑' n : ℕ, f (p.1 ^ n)) (∑' a, f a) := by
  classical
  have hS (a : A) : ∀ᶠ S : Finset P in atTop, a ∈ idealsSupported S := by
    obtain ⟨S, hS⟩ := primeFactors_supported a
    exact (eventually_ge_atTop S).mono fun T hT => hS T hT
  rw [HasProd, SummationFilter.unconditional]
  exact (tendsto_indicator_tsum f hs idealsSupported hS).congr'
    (Eventually.of_forall (primeProduct_finite f1 fmul hs))

end Euler

section IdealDirichlet

variable {K : Type*} [Field K] [NumberField K]

/-- The finite Euler products converge to the absolutely convergent ideal Dirichlet series. -/
theorem dirichletSeriesOfIdeal_hasProd_eulerProduct
    (b : (Ideal (𝓞 K))⁰ → ℂ) (hb : IsMultiplicativeOfComaximal b)
    (s : ℂ) (hs : Summable (fun a : (Ideal (𝓞 K))⁰ ↦
      ‖b a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)‖)) :
    HasProd (fun p : {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal} =>
        ∑' n : ℕ, b (p.val ^ n) / ((Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℂ) ^ (n * s)))
      (∑' a : (Ideal (𝓞 K))⁰, b a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)) := by
  classical
  let f (a : (Ideal (𝓞 K))⁰) := b a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)
  have fmul {x y : (Ideal (𝓞 K))⁰} (h : IsCoprime (x : Ideal (𝓞 K)) y.1) :
      f (x * y) = f x * f y := by
    have hco : ((x * y : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = x.1 * y.1 := rfl
    simp only [f, hb h, hco, map_mul, Nat.cast_mul]
    rw [Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]
  have hpow (p : MaxIdeals (R := 𝓞 K)) (n : ℕ) :
      f (p.1 ^ n) = b (p.1 ^ n) / ((Ideal.absNorm (p.1 : Ideal (𝓞 K)) : ℂ) ^ (n * s)) := by
    simp only [f, SubmonoidClass.coe_pow, map_pow, Nat.cast_pow]
    rw [← Complex.natCast_cpow_natCast_mul]
  simp_rw [← hpow]
  change HasProd (fun p : MaxIdeals (R := 𝓞 K) => ∑' n : ℕ, f (p.1 ^ n)) (∑' a, f a)
  have h11 : f 1 = f 1 * f 1 := by simpa using fmul (x := 1) (y := 1) (by simp [Ideal.isCoprime_iff_sup_eq])
  by_cases h1 : f 1 = 1
  · exact idealEuler_hasProd h1 (fun h => fmul h) hs
  · have h0 : f 1 = 0 := by
      have hx : f 1 * (f 1 - 1) = 0 := by rw [mul_sub, mul_one, ← h11, sub_self]
      exact (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr h1)
    have hz (a : (Ideal (𝓞 K))⁰) : f a = 0 := by
      simpa [h0] using fmul (x := a) (y := 1) (by simp [Ideal.isCoprime_iff_sup_eq])
    simp_rw [hz, tsum_zero]
    obtain ⟨p, hp, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (𝓞 K)) bot_ne_top
    haveI : p.IsMaximal := hp
    let p₀ : MaxIdeals (R := 𝓞 K) :=
      ⟨⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr (NeZero.ne p)⟩, hp⟩
    haveI : Nonempty (MaxIdeals (R := 𝓞 K)) := ⟨p₀⟩
    exact hasProd_zero_zero

end IdealDirichlet

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The absolutely convergent Dirichlet series of a multiplicative ideal function
equals the product of its prime-power series. -/
theorem dirichletSeriesOfIdeal_eq_eulerProduct
    (b : (Ideal (𝓞 K))⁰ → ℂ) (hb : IsMultiplicativeOfComaximal b)
    (s : ℂ) (hs : Summable (fun a : (Ideal (𝓞 K))⁰ ↦
      ‖b a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)‖)) :
    (∑' a : (Ideal (𝓞 K))⁰, b a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)) =
      ∏' p : {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal},
        ∑' k : ℕ, b (p.val ^ k) / ((Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℂ) ^ (k * s)) := by
  exact (dirichletSeriesOfIdeal_hasProd_eulerProduct b hb s hs).tprod_eq.symm

end NumberField.Ideal
