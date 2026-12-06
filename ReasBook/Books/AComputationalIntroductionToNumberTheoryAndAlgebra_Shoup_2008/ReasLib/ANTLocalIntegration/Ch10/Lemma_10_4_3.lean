/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 10.4.3: the source's maximal exponent `g` of the `λ(p i ^ e i)` satisfies `1 ≤ g ≤ h`

Source (Shoup, §10.4, following the prime factorization (10.13), general case of factoring with a
known multiple of `λ(n)`): with `n = ∏ i, p i ^ e i`, `r ≥ 2`, each `p i` odd, and
`λ(p i ^ e i) = t i · 2 ^ (h i)` with `t i` odd, put `g := max {h 1, …, h r}`. Since
`λ(p i ^ e i) = p i ^ (e i - 1) · (p i - 1)` is even, we have `g ≥ 1`; together with `λ(n) ∣ f` and `f = t · 2 ^ h`, one gets
`1 ≤ g ≤ h`. The exponent `h i` is not an arbitrary decomposition of `λ(p i ^ e i)`: it is the
`2`-adic valuation of that factor, so `hval` records `hfun k = padicValNat 2 (λ(p k ^ e k))`.

Here `λ(n)` is the chapter's canonical owner `Monoid.exponent (ZMod n)ˣ`. The prime factorization
(10.13) is `Nat.primeFactors` of `n ≠ 0` with exponents `n.factorization`, so the index type is
explicit. The decomposition `λ(p i ^ e i) = t i · 2 ^ (h i)` with odd `t i` is explicit data
(`tfun`, `hfun`), together with the valuation identity `hfun k = padicValNat 2 (λ(p k ^ e k))`;
the prime-power condition `2 ∣ λ(p i ^ e i)` is recorded explicitly as `hfour`.

The maximum `g` is the datum `Ch10.maxTwoExponent hfun := (Finset.univ.image hfun).sup id`,
with the companion `maxTwoExponent_spec`. The step `g ≤ Nat.maxPowDiv 2 λ(n)` is owned by the
companion `maxTwoExponent_le_lcm_maxPowDiv`, which uses the source's
`λ(n) = lcm i, λ(p i ^ e i)` comparison; the step to `h` uses `λ(n) ∣ f` with `f ≠ 0` and
`Nat.maxPowDiv.le_of_dvd`.

The upper bound follows by passing a power of two through divisibility of the component exponents.
-/

@[expose] public section

namespace Ch10

open Monoid

/-- The source's `g = max {h 1, …, h r}` for the factor exponents `h : ι → ℕ`: the supremum of
the image of `h` over the finite index type `ι`. -/
noncomputable def maxTwoExponent {ι : Type*} [Fintype ι] (h : ι → ℕ) : ℕ :=
  (Finset.univ.image h).sup id

/-- Companion spec for `Ch10.maxTwoExponent`: `h k ≤ g` for every index and `g` is attained by
some `k`. -/
theorem maxTwoExponent_spec {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty ι] (h : ι → ℕ) :
    (∀ k, h k ≤ maxTwoExponent h) ∧ ∃ k, maxTwoExponent h = h k := by
  constructor
  · intro k
    exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  · have hne : (Finset.univ.image h).Nonempty := Finset.univ_nonempty.image h
    obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup _ hne id
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨k, heq⟩

/-- The maximum `g = max {h 1, …, h r}` over a finite index type is bounded by any common upper
bound of the exponents: if `h i ≤ c` for every `i`, then `maxTwoExponent h ≤ c`. -/
theorem maxTwoExponent_le_of_forall_le {ι : Type*} [Fintype ι] {h : ι → ℕ} {c : ℕ}
    (hbound : ∀ i, h i ≤ c) : maxTwoExponent h ≤ c := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
  exact hbound i

/-- Lemma 10.4.3 (1): with the prime factorization (10.13) `n = ∏ i, p i ^ e i` reindexed by
`n.primeFactors`, nonempty so that `r ≥ 2` covers the actual cases, the prime-power condition
`2 ∣ λ(p i ^ e i)` for odd primes,
`λ(p i ^ e i) = t i · 2 ^ (h i)` with `t i` odd, and `h i = padicValNat 2 (λ(p i ^ e i))`,
the maximal exponent `g = max {h 1, …, h r}` satisfies `1 ≤ g`. -/
theorem maxTwoExponent_bounds_one {n : ℕ} (tfun hfun : n.primeFactors → ℕ)
    (hlocal : ∀ k : n.primeFactors,
      Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ = tfun k * 2 ^ (hfun k))
    (htfun : ∀ k : n.primeFactors, Odd (tfun k))
    (hfour : ∀ k : n.primeFactors,
      2 ∣ Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ)
    (hval : ∀ k : n.primeFactors,
      hfun k = padicValNat 2 (Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ))
    (hne : n.primeFactors.Nonempty) :
    1 ≤ maxTwoExponent hfun := by
  obtain ⟨k, hk⟩ := hne
  let i : n.primeFactors := ⟨k, hk⟩
  have hi : 1 ≤ hfun i := by
    by_contra! h
    have hz : hfun i = 0 := by omega
    have he := hfour i
    rw [hlocal i, hz, pow_zero, mul_one] at he
    obtain ⟨u, hu⟩ := htfun i
    omega
  exact hi.trans (Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

/-- Lemma 10.4.3 (2): with the prime factorization (10.13) reindexed by `n.primeFactors` and
nonempty (`n ≠ 1`, matching the source setup for `r ≥ 2`), `λ(p i ^ e i) = t i · 2 ^ (h i)` where
`t i` is the odd part `λ(p i ^ e i) / 2 ^ padicValNat 2 (λ(p i ^ e i))` (`htoddfun`; in particular
`t i` is odd) and `λ(p i ^ e i) ≠ 0`, the source's CRT comparison
`λ(n) = lcm i, λ(p i ^ e i)`, a nonzero multiple `f ≠ 0` of `λ(n) = Monoid.exponent (ZMod n)ˣ`
written as `f = t · 2 ^ h` so that `Nat.maxPowDiv 2 f = h`, the maximal exponent
`g = max {h 1, …, h r}` satisfies `g ≤ h`. -/
theorem maxTwoExponent_bounds_two {n f h : ℕ} (tfun hfun : n.primeFactors → ℕ)
    (hn : n ≠ 1)
    (hlocal : ∀ k : n.primeFactors,
      Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ = tfun k * 2 ^ (hfun k))
    (htfun : ∀ k : n.primeFactors, Odd (tfun k))
    (htoddfun : ∀ k : n.primeFactors,
      tfun k = Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ /
        2 ^ padicValNat 2 (Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ))
    (hfac_ne : ∀ k : n.primeFactors,
      Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ ≠ 0)
    (hlcm : n.primeFactors.lcm
        (fun k ↦ Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ) =
      Monoid.exponent (ZMod n)ˣ)
    (hlam : Monoid.exponent (ZMod n)ˣ ∣ f)
    (hf : f ≠ 0) (hh : Nat.maxPowDiv 2 f = h) :
    maxTwoExponent hfun ≤ h := by
  apply maxTwoExponent_le_of_forall_le
  intro k
  rw [← hh]
  apply (Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) hf).mp
  have hloc : 2 ^ hfun k ∣
      exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ := by
    rw [hlocal k]
    exact dvd_mul_left _ _
  apply dvd_trans hloc
  apply dvd_trans ?_ hlam
  rw [← hlcm]
  exact Finset.dvd_lcm k.property

/-- The `lcm` comparison behind `g ≤ h`. With `λ(p i ^ e i) = t i · 2 ^ (h i)`, `t i` the odd part
`λ(p i ^ e i) / 2 ^ padicValNat 2 (λ(p i ^ e i))` (`htoddfun`; in particular `t i` is odd), and
nonzero `λ(p i ^ e i)`, the `2`-adic exponent of each factor is exactly `h i`; since `λ(n)` is the
`lcm` of the per-factor exponents (the source's `λ(n) = lcm i, λ(p i ^ e i)` step), the `2`-adic
exponent of `λ(n)` is `max i, h i`, so
`maxTwoExponent hfun ≤ Nat.maxPowDiv 2 (Monoid.exponent (ZMod n)ˣ)`. -/
theorem maxTwoExponent_le_lcm_maxPowDiv {n : ℕ} (tfun hfun : n.primeFactors → ℕ)
    (hlocal : ∀ k : n.primeFactors,
      Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ = tfun k * 2 ^ (hfun k))
    (htfun : ∀ k : n.primeFactors, Odd (tfun k))
    (htoddfun : ∀ k : n.primeFactors,
      tfun k = Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ /
        2 ^ padicValNat 2 (Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ))
    (hfac_ne : ∀ k : n.primeFactors,
      Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ ≠ 0)
    (hlcm : n.primeFactors.lcm
        (fun k ↦ Monoid.exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ) =
      Monoid.exponent (ZMod n)ˣ) :
    maxTwoExponent hfun ≤ Nat.maxPowDiv 2 (Monoid.exponent (ZMod n)ˣ) := by
  apply maxTwoExponent_le_of_forall_le
  intro k
  have hnz : exponent (ZMod n)ˣ ≠ 0 := by
    rw [← hlcm]
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact hfac_ne ⟨i, hi⟩
  apply (Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) hnz).mp
  rw [← hlcm]
  have hloc : 2 ^ hfun k ∣ exponent (ZMod ((k : ℕ) ^ n.factorization (k : ℕ)))ˣ := by
    rw [hlocal k]
    exact dvd_mul_left _ _
  exact hloc.trans (Finset.dvd_lcm k.property)

/-- The upper bound `g ≤ h`: with `f ≠ 0` a multiple of `λ(n) = Monoid.exponent (ZMod n)ˣ` and
`Nat.maxPowDiv 2 f = h`, the bound `g ≤ Nat.maxPowDiv 2 λ(n)` gives `g ≤ h`. -/
theorem maxTwoExponent_le_maxPowDiv {n f h : ℕ} (hfun : n.primeFactors → ℕ)
    (hlam : Monoid.exponent (ZMod n)ˣ ∣ f)
    (hf : f ≠ 0) (hh : Nat.maxPowDiv 2 f = h)
    (hg_le_lambda : maxTwoExponent hfun ≤ Nat.maxPowDiv 2 (Monoid.exponent (ZMod n)ˣ)) :
    maxTwoExponent hfun ≤ h := by
  rw [← hh]
  by_cases hz : exponent (ZMod n)ˣ = 0
  · simp [hz] at hg_le_lambda
    exact hg_le_lambda.trans (Nat.zero_le _)
  · exact hg_le_lambda.trans ((Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) hf).mp
      ((pow_padicValNat_dvd (p := 2) (n := exponent (ZMod n)ˣ)).trans hlam))

private theorem foldl_max_le_of_bound (xs : List ℕ) (u c : ℕ)
    (hu : u ≤ c) (hx : ∀ x ∈ xs, x ≤ c) : xs.foldl max u ≤ c := by
  induction xs generalizing u with
  | nil => exact hu
  | cons x xs ih =>
    change xs.foldl max (max u x) ≤ c
    apply ih
    · exact max_le hu (hx _ (List.mem_cons_self ..))
    · exact fun a ha ↦ hx _ (List.mem_cons_of_mem _ ha)

private theorem foldl_max_ge_member (xs : List ℕ) (u : ℕ) :
    u ≤ xs.foldl max u ∧ ∀ x ∈ xs, x ≤ xs.foldl max u := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hu, hxs⟩ := ih (max u x)
    refine ⟨(le_max_left _ _).trans hu, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact (le_max_right _ _).trans hu
    · exact hxs _ h

open ANTLocal.Primality ANTLocal.ExponentFactoring in
theorem exponentFactoring_maximumH_bounds (n r f : ℕ)
    (F : ANTLocal.Primality.OddFactorization n r)
    (hr : 2 ≤ r) (hf : 0 < f) (hMultiple : ANTLocal.ExponentFactoring.reducedTotient n ∣ f) :
    1 ≤ ANTLocal.ExponentFactoring.maximumH F ∧
      ANTLocal.ExponentFactoring.maximumH F ≤ ANTLocal.ExponentFactoring.twoExp f := by
  change 1 ≤ (List.ofFn (componentH F)).foldl max 0 ∧
    (List.ofFn (componentH F)).foldl max 0 ≤ f.factorization 2
  have hFormula (i : Fin r) : ArithmeticFunction.carmichael (F.p i ^ F.e i) =
      componentOrder F i := by
    have hp2 : F.p i ≠ 2 := by obtain ⟨k, hk⟩ := F.odd i; omega
    rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two _ (F.prime i) hp2,
      Nat.totient_prime_pow (F.prime i) (F.exponent_pos i)]
    rfl
  have hgcd (i : Fin r) : componentOrder F i ∣ f := by
    rw [← hFormula]
    apply dvd_trans (ArithmeticFunction.carmichael_dvd ?_) hMultiple
    have hprod : F.p i ^ F.e i ∣ ∏ j, F.p j ^ F.e j :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hprod.trans ⟨1, by simpa only [Nat.mul_one] using F.product_eq⟩
  have hp (i : Fin r) : 0 < componentOrder F i := by
    have h := (F.prime i).one_lt
    unfold componentOrder
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  constructor
  · let i : Fin r := ⟨0, by omega⟩
    have h_even : 2 ∣ componentOrder F i := by
      unfold componentOrder
      apply dvd_mul_of_dvd_right
      obtain ⟨k, hk⟩ := F.odd i
      exact ⟨k, by omega⟩
    have hi : 0 < componentH F i :=
      Nat.prime_two.factorization_pos_of_dvd (hp i).ne' h_even
    exact hi.trans_le ((foldl_max_ge_member _ _).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · apply foldl_max_le_of_bound _ _ _ (Nat.zero_le _)
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ((Nat.factorization_le_iff_dvd (hp i).ne' hf.ne').mpr (hgcd i)) 2

end Ch10
