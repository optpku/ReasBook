/-
Copyright (c) 2021 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Yankun Wang

Adapted in part from Mathlib.RingTheory.Henselian (mathlib v4.32.0).
The Number Fields development and adaptations are by Yankun Wang.
-/
module

public import NumberFields_Keune_2023.Ch11.Lemma_11_41_PrincipalUnits
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Theorem 11.22 · Keune, *Number Fields* -/

@[expose] public section

open scoped WithZero

noncomputable section
open Polynomial IsLocalRing Function List
open scoped Ring
open scoped BigOperators

namespace DVRRoot

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The simple-root lifting property, in the form needed below. -/
def SimpleRootLift (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ (f : R[X]) (x : R),
    f.eval x ∈ IsLocalRing.maximalIdeal R →
    IsUnit ((derivative f).eval x) →
    ∃ y : R, f.eval y = 0

/-- Newton iteration for a simple root in an adically complete local ring, adapted from
mathlib's `IsAdicComplete.henselianRing` (the iteration does not require monicity). -/
private theorem simpleRootLift_of_adic [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    SimpleRootLift R := by
    intro f a₀ h₁ hunit
    let I := IsLocalRing.maximalIdeal R
    have h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)) :=
      hunit.map (Ideal.Quotient.mk I)
    classical
      let f' := derivative f
      -- we define a sequence `c n` by starting at `a₀` and then continually
      -- applying the function sending `b` to `b - f(b)/f'(b)` (Newton's method).
      -- Note that `f'.eval b` is a unit, because `b` has the same residue as `a₀` modulo `I`.
      let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
      have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := by
        intro n
        simp only [c]
      -- we now spend some time determining properties of the sequence `c : ℕ → R`
      -- `hc_mod`: for every `n`, we have `c n ≡ a₀ [SMOD I]`
      -- `hf'c`  : for every `n`, `f'.eval (c n)` is a unit
      -- `hfcI`  : for every `n`, `f.eval (c n)` is contained in `I ^ (n+1)`
      have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => ?_
        rw [hc, sub_eq_add_neg, ← add_zero a₀]
        refine ih.add ?_
        rw [SModEq.zero, Ideal.neg_mem_iff]
        refine I.mul_mem_right _ ?_
        rw [← SModEq.zero] at h₁ ⊢
        exact (ih.eval f).trans h₁
      have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
        intro n
        haveI := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
        apply IsUnit.of_map (Ideal.Quotient.mk I)
        convert! h₂ using 1
        exact SModEq.def.mp ((hc_mod n).eval _)
      have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
        intro n
        induction n with
        | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
        | succ n ih => ?_
        rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
          add_neg_cancel_comm]
        rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
          Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
        swap
        · intro i
          rw [zero_mul]
        refine Ideal.add_mem _ ?_ ?_
        · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
            taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
            mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
          exact Ideal.zero_mem _
        · refine Submodule.sum_mem _ ?_
          simp only [Finset.mem_Ico]
          rintro i ⟨h2i, _⟩
          have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
          refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
          rw [pow_mul']
          exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
      -- we are now in the position to show that `c : ℕ → R` is a Cauchy sequence
      have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
        intro m n hmn
        rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        clear hmn
        induction k with
        | zero => rw [add_zero]
        | succ k ih => ?_
        rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
        refine ih.add ?_
        symm
        rw [SModEq.zero, Ideal.neg_mem_iff]
        refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
        rw [add_assoc]
        exact le_self_add
      -- hence the sequence converges to some limit point `a`, which is the `a` we are looking for
      obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
      refine ⟨a, ?_⟩
      · suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] by exact IsHausdorff.haus' _ this
        intro n
        specialize ha n
        rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
        refine (ha.symm.eval f).trans ?_
        rw [SModEq.zero]
        exact Ideal.pow_le_pow_right le_self_add (hfcI _)

/-- A polynomial whose reduction is affine with invertible slope has a root. -/
lemma affine_lift (H : SimpleRootLift R) {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (b : R) (u : Rˣ) (Q : R[X]) :
    ∃ x : R, b + (u : R) * x + π * Q.eval x = 0 := by
  let f : R[X] := C b + C (u : R) * X + C π * Q
  let x : R := -((↑(u⁻¹) : R) * b)
  have hx : b + (u : R) * x = 0 := by
    dsimp [x]
    rw [mul_neg, ← mul_assoc]
    simp
  have hf : f.eval x ∈ IsLocalRing.maximalIdeal R := by
    simp only [f, eval_add, eval_mul, eval_C, eval_X, hx, zero_add]
    exact (IsLocalRing.maximalIdeal R).mul_mem_right _ hπ
  have hd : IsUnit ((derivative f).eval x) := by
    have he : (derivative f).eval x =
        (u : R) + π * (derivative Q).eval x := by
      simp [f, derivative_mul]
    rw [he]
    by_contra hn
    have hm : (u : R) + π * (derivative Q).eval x ∈
        IsLocalRing.maximalIdeal R := hn
    have hq : π * (derivative Q).eval x ∈
        IsLocalRing.maximalIdeal R :=
      (IsLocalRing.maximalIdeal R).mul_mem_right _ hπ
    have hu := (IsLocalRing.maximalIdeal R).sub_mem hm hq
    rw [add_sub_cancel_right] at hu
    exact (show ¬ IsUnit (u : R) from hu) u.isUnit
  obtain ⟨y, hy⟩ := H f x hf hd
  exact ⟨y, by simpa [f] using hy⟩

/-- A natural number prime to the residue characteristic is a unit. -/
lemma nat_unit {p n : ℕ}
    [CharP (R ⧸ IsLocalRing.maximalIdeal R) p]
    (hn : ¬ p ∣ n) : IsUnit (n : R) := by
  by_contra h
  have hm : (n : R) ∈ IsLocalRing.maximalIdeal R := h
  apply hn
  apply (CharP.cast_eq_zero_iff
    (R ⧸ IsLocalRing.maximalIdeal R) p n).mp
  rw [← map_natCast (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hm

/-- The prime-to-residue-characteristic case of root extraction. -/
lemma prime_to_p_root (H : SimpleRootLift R) {π a : R} {p n t : ℕ}
    [CharP (R ⧸ IsLocalRing.maximalIdeal R) p]
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hn : ¬ p ∣ n) (ht : 0 < t) (ha : π ^ t ∣ a - 1) :
    ∃ x : R, x ^ n = a := by
  have hd : π ∣ a - 1 := by
    have h : π ^ 1 ∣ π ^ t := pow_dvd_pow π ht
    rw [pow_one] at h
    exact h.trans ha
  obtain ⟨c, hc⟩ := hd
  let f : R[X] := X ^ n - C a
  have hf : f.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    simp only [f, eval_sub, eval_pow, eval_X, one_pow, eval_C]
    rw [← neg_sub, hc]
    exact (IsLocalRing.maximalIdeal R).neg_mem
      ((IsLocalRing.maximalIdeal R).mul_mem_right _ hπ)
  have hder : IsUnit ((derivative f).eval 1) := by
    simpa [f, derivative_X_pow] using
      (nat_unit (R := R) (p := p) hn)
  obtain ⟨x, hx⟩ := H f 1 hf hder
  refine ⟨x, sub_eq_zero.mp ?_⟩
  simpa [f] using hx

/-- Every nonlinear binomial coefficient has one extra factor of π
    after scaling by π^(s+e). -/
lemma coefficient_dvd {π : R} {p e s k : ℕ} (hp : p.Prime)
    (u : Rˣ) (hu : π ^ e * (u : R) = (p : R))
    (hs : e < s * (p - 1)) (hk : 2 ≤ k) (hkp : k ≤ p) :
    π ^ (s + e + 1) ∣ (π ^ s) ^ k * (p.choose k : R) := by
  have hs0 : 0 < s := by
    by_contra! h
    have hz : s = 0 := by omega
    simp [hz] at hs
  rw [← pow_mul]
  rcases hkp.eq_or_lt with h | h
  · subst k
    have hmul := Nat.mul_sub s p 1
    rw [mul_one] at hmul
    have hle := Nat.mul_le_mul_left s hp.one_lt.le
    rw [mul_one] at hle
    have hexp : s + e + 1 ≤ s * p := by omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow π hexp) _
  · have hc : p ∣ p.choose k := by
      apply hp.dvd_choose_self <;> omega
    obtain ⟨d, hd⟩ := hc
    rw [hd, Nat.cast_mul, ← hu, ← mul_assoc, ← mul_assoc, ← pow_add]
    have hmul := Nat.mul_le_mul_left s hk
    rw [Nat.mul_two] at hmul
    have hexp : s + e + 1 ≤ s * k + e := by omega
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow π hexp) _) _

/-- Integral binomial expansion, with the nonlinear tail factored out.
    This avoids division in the polynomial ring. -/
lemma scaled_expansion {π : R} {p e s : ℕ} (hp : p.Prime)
    (u : Rˣ) (hu : π ^ e * (u : R) = (p : R))
    (hs : e < s * (p - 1)) :
    ∃ Q : R[X],
      (1 + C (π ^ s) * X) ^ p =
        1 + C (π ^ (s + e)) * (C (u : R) * X + C π * Q) := by
  let F : ℕ → R[X] := fun k =>
    (C (π ^ s) * X) ^ k * (p.choose k : R[X])
  have hF (k : ℕ) : F k =
      C ((π ^ s) ^ k * (p.choose k : R)) * X ^ k := by
    simp only [F, mul_pow, map_mul, map_pow, map_natCast]
    ring
  have htail (k : ℕ) (hk : 2 ≤ k) (hkp : k ≤ p) :
      C (π ^ (s + e + 1)) ∣ F k := by
    rw [hF]
    obtain ⟨d, hd⟩ := coefficient_dvd hp u hu hs hk hkp
    rw [hd, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hzero : F 0 = 1 := by simp [F]
  have hone : F 1 = C (π ^ (s + e)) * (C (u : R) * X) := by
    have h : π ^ s * (p : R) = π ^ (s + e) * (u : R) := by
      rw [← hu, pow_add, mul_assoc]
    rw [hF, pow_one, pow_one, Nat.choose_one_right, h, map_mul, mul_assoc]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 2 := by
    exact ⟨p - 2, by have := hp.two_le; omega⟩
  have hsum : C (π ^ (s + e + 1)) ∣
      ∑ k ∈ Finset.range (m + 1), F (k + 1 + 1) := by
    apply Finset.dvd_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact htail _ (by omega) (by omega)
  obtain ⟨Q, hQ⟩ := hsum
  refine ⟨Q, ?_⟩
  have hexp : (1 + C (π ^ s) * X) ^ p =
      ∑ k ∈ Finset.range (m + 1 + 1 + 1), F k := by
    rw [add_comm, add_pow]
    rw [show p + 1 = m + 1 + 1 + 1 by omega]
    simp only [F, one_pow, mul_one]
  rw [hexp, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [hQ, hone, hzero, pow_succ π (s + e), map_mul]
  ring

/-- One p-th root, with the required loss of exactly e in depth. -/
lemma pth_root_step (H : SimpleRootLift R) {π a : R} {p e s : ℕ}
    (hp : p.Prime) (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (u : Rˣ) (hu : π ^ e * (u : R) = (p : R))
    (hs : e < s * (p - 1)) (ha : π ^ (s + e) ∣ a - 1) :
    ∃ y : R, y ^ p = a ∧ π ^ s ∣ y - 1 := by
  obtain ⟨Q, hQ⟩ := scaled_expansion hp u hu hs
  have hd : π ^ (s + e) ∣ 1 - a := by
    rw [← neg_sub]
    exact dvd_neg.mpr ha
  obtain ⟨b, hb⟩ := hd
  obtain ⟨x, hx⟩ := affine_lift H hπ b u Q
  have hv := congrArg (Polynomial.eval x) hQ
  simp only [eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X] at hv
  refine ⟨1 + π ^ s * x, ?_, ?_⟩
  · rw [hv]
    linear_combination hb + π ^ (s + e) * hx
  · exact ⟨x, by ring⟩

/-- The depth inequality needed for a single p-th root. -/
lemma depth_step {p e t : ℕ} (hp : p.Prime)
    (h : e < t * (p - 1) - e * (p - 1)) :
    e < (t - e) * (p - 1) := by
  rwa [Nat.sub_mul]

/-- Removing one factor p from the exponent and e from the depth
    preserves the target inequality. -/
lemma depth_iteration {p e t v : ℕ}
    (h : e * ((1 + v) * (p - 1) + 1) < t * (p - 1)) :
    e * (v * (p - 1) + 1) < (t - e) * (p - 1) := by
  rw [Nat.sub_mul]
  have heq : e * ((1 + v) * (p - 1) + 1) =
      e * (v * (p - 1) + 1) + e * (p - 1) := by ring
  rw [heq] at h
  omega

/-- Root extraction in a Henselian local ring with ramification index e.
    In particular, this applies to a complete DVR of mixed characteristic. -/
theorem exists_pow_eq_of_depth
    {p : ℕ} [Fact p.Prime]
    [CharP (R ⧸ IsLocalRing.maximalIdeal R) p]
    (H : SimpleRootLift R) {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    {e : ℕ} (hassoc : Associated (p : R) (π ^ e))
    (n t : ℕ) (a : R) (hn : 0 < n)
    (ha : π ^ t ∣ a - 1)
    (ht : e * (padicValNat p n * (p - 1) + 1) < t * (p - 1)) :
    ∃ x : R, x ^ n = a := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := hassoc.symm
  induction n using Nat.strong_induction_on generalizing t a with
  | h n ih =>
    have ht0 : 0 < t := by
      by_contra! h
      have hz : t = 0 := by omega
      simp [hz] at ht
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (by
        intro h
        simp [h] at hn)
      have hlt : m < p * m := by
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
      have hv : padicValNat p (p * m) = 1 + padicValNat p m := by
        rw [padicValNat.mul hp.ne_zero hm.ne', padicValNat.self]
        exact hp.one_lt
      rw [hv] at ht
      have hnext := depth_iteration ht
      have hle : e ≤ e * (padicValNat p m * (p - 1) + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hs : e < (t - e) * (p - 1) := lt_of_le_of_lt hle hnext
      have het : e ≤ t := by
        by_contra! h
        have hz : t - e = 0 := Nat.sub_eq_zero_of_le h.le
        simp [hz] at hs
      have ha' : π ^ (t - e + e) ∣ a - 1 := by
        rwa [Nat.sub_add_cancel het]
      obtain ⟨b, hb, hb'⟩ := pth_root_step H hp hπ u hu hs ha'
      obtain ⟨x, hx⟩ := ih m hlt (t - e) b hm hb' hnext
      refine ⟨x, ?_⟩
      rw [Nat.mul_comm, pow_mul, hx, hb]
    · exact prime_to_p_root H hπ hd ht0 ha

/-- Local lifting at rational p-depth, including p=2. -/
lemma deep_root [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {p : ℕ} (hp : p.Prime) (h : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (a : R) (ha : (p : R) ^ 3 ∣ a - 1) :
    ∃ y : R, y ^ p = a ∧ (p : R)^2 ∣ y - 1 :=
  pth_root_step (simpleRootLift_of_adic (R := R)) (π := (p : R)) (s := 2) (e := 1)
    hp h 1 (by simp) (by have := hp.two_le; omega) ha

/-- A prime-to-p root of a principal unit in a complete local ring. -/
lemma tame_root [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {p n : ℕ} [CharP (R ⧸ IsLocalRing.maximalIdeal R) p]
    (h : (p : R) ∈ IsLocalRing.maximalIdeal R) (hn : ¬ p ∣ n) (a : R) :
    ∃ y : R, y ^ n = 1 + (p : R)*a :=
  prime_to_p_root (simpleRootLift_of_adic (R := R)) (t := 1) h hn (by decide)
    (by simp)

/-- Extract roots at arbitrary positive depth, in either characteristic. -/
lemma principal_root [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {p n : ℕ} [CharP (R ⧸ IsLocalRing.maximalIdeal R) p]
    (t : R) (h : t ∈ IsLocalRing.maximalIdeal R) (hn : ¬ p ∣ n) (a : R) :
    ∃ y : R, y ^ n = 1 + t*a :=
  prime_to_p_root (simpleRootLift_of_adic (R := R)) (t := 1) h hn (by decide)
    (by simp)

end DVRRoot

universe u

namespace ValuationSubring

theorem higherPrincipalUnitGroup_le_powMonoidHom_range
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {p : ℕ} [Fact p.Prime]
    (v : Valuation F ℤᵐ⁰) [v.Compatible] [v.IsRankOneDiscrete]
    [CharP (IsLocalRing.ResidueField v.valuationSubring) p]
    (hv : Function.Surjective v) (e : ℕ) (he : v (p : F) = (WithZero.exp (-1 : ℤ)) ^ e)
    {n t : ℕ} (hn : n ≠ 0)
    (ht : e * (padicValNat p n * (p - 1) + 1) < t * (p - 1)) :
    v.valuationSubring.higherPrincipalUnitGroup t ≤ (powMonoidHom n : Fˣ →* Fˣ).range :=
  by
  intro a ha
  obtain ⟨_, b, hb, hab⟩ := ha
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  have hR : v.valuationSubring = (ValuativeRel.valuation F).valuationSubring :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv v (ValuativeRel.valuation F))
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal v.valuationSubring) v.valuationSubring := by
    rw [hR]
    change IsAdicComplete (maximalIdeal ↥(ValuativeRel.valuation F).integer) ↥(ValuativeRel.valuation F).integer
    infer_instance
  obtain ⟨π₀, hπ₀⟩ := hv (WithZero.exp (-1 : ℤ))
  have hπlt : v π₀ < 1 := by
    rw [hπ₀, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by norm_num)
  let π : v.valuationSubring := ⟨π₀,hπlt.le⟩
  have hπval : v (π : F) = WithZero.exp (-1 : ℤ) := hπ₀
  have hπ : v.IsUniformizer (π : F) := by
    rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective hv]
    exact hπval
  have hπmem : π ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
    apply (IsLocalRing.mem_maximalIdeal π).mpr
    exact hπ.not_isUnit
  have hπne : (π : F) ≠ 0 := hπ.ne_zero
  let u0 : F := ((π : F)^e)⁻¹ * (p : F)
  have huval : v u0 = 1 := by
    rw [map_mul, map_inv₀, map_pow, hπval, he]
    exact inv_mul_cancel₀ (pow_ne_zero _ (by simp))
  let u : v.valuationSubring := ⟨u0,huval.le⟩
  have hu : IsUnit u := (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers v)).mpr huval
  have hpu : π ^ e * u = (p : v.valuationSubring) := by
    apply Subtype.ext
    change (π : F)^e * (((π : F)^e)⁻¹ * (p : F)) = (p : F)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hπne), one_mul]
  have hassoc : Associated (p : v.valuationSubring) (π ^ e) := by
    symm
    exact ⟨hu.unit, by rw [IsUnit.unit_spec, hpu]⟩
  have hb' : π ^ t ∣ b := by
    have hgen := Valuation.IsUniformizer.is_generator hπ
    rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
    exact hb
  have ha' : π ^ t ∣ (1 + b : v.valuationSubring) - 1 := by simpa using hb'
  letI : CharP (↥v.valuationSubring ⧸ maximalIdeal ↥v.valuationSubring) p :=
    (inferInstance : CharP (IsLocalRing.ResidueField ↥v.valuationSubring) p)
  obtain ⟨x,hx⟩ := DVRRoot.exists_pow_eq_of_depth
    (DVRRoot.simpleRootLift_of_adic (R := v.valuationSubring)) hπmem hassoc n t (1+b)
    (Nat.pos_of_ne_zero hn) ha' ht
  have hxF : (x : F)^n = (a : F) := by
    rw [hab]
    exact congrArg (fun z : v.valuationSubring => (z : F)) hx
  have hxn : (x : F) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn] at hxF
    exact a.ne_zero hxF.symm
  refine ⟨Units.mk0 (x : F) hxn, ?_⟩
  apply Units.ext
  exact hxF

/-- Elementwise form of the containment `1 + 𝔭 ^ t ⊆ F^{*n}`: under the hypotheses of
`higherPrincipalUnitGroup_le_powMonoidHom_range`, every `α ∈ 1 + 𝔭 ^ t` admits `β ∈ Fˣ` with
`β ^ n = α`. -/
theorem exists_pow_eq_of_mem_higherPrincipalUnitGroup
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {p : ℕ} [Fact p.Prime]
    (v : Valuation F ℤᵐ⁰) [v.Compatible] [v.IsRankOneDiscrete]
    [CharP (IsLocalRing.ResidueField v.valuationSubring) p]
    (hv : Function.Surjective v) (e : ℕ) (he : v (p : F) = (WithZero.exp (-1 : ℤ)) ^ e)
    {n t : ℕ} (hn : n ≠ 0)
    (ht : e * (padicValNat p n * (p - 1) + 1) < t * (p - 1))
    {α : Fˣ} (hα : α ∈ v.valuationSubring.higherPrincipalUnitGroup t) :
    ∃ β : Fˣ, β ^ n = α :=
  by
  exact higherPrincipalUnitGroup_le_powMonoidHom_range v hv e he hn ht hα

end ValuationSubring

theorem ramificationThreshold_iff_rat {e t p n : ℕ} (hp : 2 ≤ p) :
    e * (padicValNat p n * (p - 1) + 1) < t * (p - 1) ↔
      (e : ℚ) * (padicValNat p n : ℚ) + (e : ℚ) / ((p : ℚ) - 1) < (t : ℚ) :=
  by
  have hp' : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have h₁ : ((e * (padicValNat p n * (p - 1) + 1) : ℕ) : ℚ) =
      (e : ℚ) * ((padicValNat p n : ℚ) * ((p : ℚ) - 1) + 1) := by
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    rfl
  have h₂ : ((t * (p - 1) : ℕ) : ℚ) = (t : ℚ) * ((p : ℚ) - 1) := by
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    rfl
  rw [← Nat.cast_lt (α := ℚ), h₁, h₂]
  constructor
  · intro h
    have hdiv : (e : ℚ) / ((p : ℚ)-1) < (t : ℚ) - (e : ℚ)*(padicValNat p n : ℚ) :=
      (div_lt_iff₀ hp').mpr (by nlinarith only [h])
    linarith
  · intro h
    have hdiv : (e : ℚ) / ((p : ℚ)-1) < (t : ℚ) - (e : ℚ)*(padicValNat p n : ℚ) := by linarith
    have hh := (div_lt_iff₀ hp').mp hdiv
    nlinarith only [hh]
