/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_21_Filtration
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

open scoped BigOperators

universe u v

namespace Ideal

variable {S : Type u} [CommRing S]

noncomputable def hasseHerbrandPhi (I : Ideal S) (G : Type v) [Group G] [MulAction G S] [Finite G]
    (x : ℝ) : ℝ :=
  if x ≤ -1 then (Nat.card G : ℝ) / (Nat.card (I.inertia G) : ℝ) * (x + 1) - 1
  else if x ≤ 0 then x
  else
    ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.card ((I ^ (k + 1)).inertia G) : ℝ)) +
        (x - (⌊x⌋₊ : ℝ)) * (Nat.card ((I ^ (⌊x⌋₊ + 2)).inertia G) : ℝ)) /
      (Nat.card (I.inertia G) : ℝ)

variable (I : Ideal S) (G : Type v) [Group G] [MulAction G S] [Finite G]

/-- The branch of the Hasse–Herbrand function `φ` below `-1`: for `x ≤ -1` the slope is
`#G / #(V₀)`, the index of the inertia subgroup in the acting group. -/
theorem hasseHerbrandPhi_of_le_neg_one (x : ℝ) (hx : x ≤ -1) :
    hasseHerbrandPhi I G x = (Nat.card G : ℝ) / (Nat.card (I.inertia G) : ℝ) * (x + 1) - 1 :=
  by rw [hasseHerbrandPhi, if_pos hx]

/-- The base branch of the Hasse–Herbrand function: `φ` is the identity on `[-1, 0]`. -/
theorem hasseHerbrandPhi_of_mem_Icc_neg_one_zero (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    hasseHerbrandPhi I G x = x :=
  by
    by_cases h : x ≤ -1
    · have h' : x = -1 := le_antisymm h hx.1
      subst x
      rw [hasseHerbrandPhi_of_le_neg_one I G (-1) le_rfl]
      ring
    · simp [hasseHerbrandPhi, h, hx.2]

private theorem sum_Icc_add_one (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (m + 1), f k) = (∑ k ∈ Finset.Icc 1 m, f k) + f (m + 1) := by
  have h : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert]
  · exact add_comm _ _
  · simp

/-- The piece of the Hasse–Herbrand function `φ` on the interval `[m, m + 1]`: it is the affine
function of slope `#(V_{m+1}) / #(V₀)` through the partial sums of the orders `#(Vᵢ)`. -/
theorem hasseHerbrandPhi_of_mem_Icc (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (m : ℝ) (m + 1)) :
    hasseHerbrandPhi I G x =
      ((∑ k ∈ Finset.Icc 1 m, (Nat.card ((I ^ (k + 1)).inertia G) : ℝ)) +
          (x - (m : ℝ)) * (Nat.card ((I ^ (m + 2)).inertia G) : ℝ)) /
        (Nat.card (I.inertia G) : ℝ) :=
  by
    have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hx.1
    by_cases h0 : x = 0
    · subst x
      have hm0 : m = 0 := by exact_mod_cast le_antisymm hx.1 (Nat.cast_nonneg m)
      subst m
      norm_num [hasseHerbrandPhi]
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      have hm₁ : m ≤ ⌊x⌋₊ := Nat.le_floor hx.1
      have hm₂ : ⌊x⌋₊ < m + 2 := (Nat.floor_lt hx0).2 (by push_cast; linarith [hx.2])
      rw [hasseHerbrandPhi, if_neg (by linarith), if_neg hxpos.not_ge]
      have hf : ⌊x⌋₊ = m ∨ ⌊x⌋₊ = m + 1 := by omega
      rcases hf with hf | hf
      · rw [hf]
      · have hx' : x = ((m + 1 : ℕ) : ℝ) := by
          have hp := Nat.floor_le hx0
          rw [hf] at hp
          exact le_antisymm (by simpa using hx.2) hp
        rw [hf, sum_Icc_add_one, hx']
        push_cast
        ring

omit [Finite G] in
private theorem sum_biquadratic_ramification_orders
    (h1 : Nat.card ((I ^ 2).inertia G) = 4)
    (h2 : Nat.card ((I ^ 3).inertia G) = 2)
    (h3 : Nat.card ((I ^ 4).inertia G) = 2)
    (h4 : ∀ k : ℕ, 4 ≤ k → Nat.card ((I ^ (k + 1)).inertia G) = 1)
    (m : ℕ) (hm : 3 ≤ m) :
    (∑ k ∈ Finset.Icc 1 m, (Nat.card ((I ^ (k + 1)).inertia G) : ℝ)) = m + 5 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction n with
  | zero =>
      rw [Nat.add_zero, sum_Icc_add_one, sum_Icc_add_one, sum_Icc_add_one,
        show (Finset.Icc 1 0 : Finset ℕ) = ∅ by decide, Finset.sum_empty]
      change (0 + (Nat.card ((I ^ 2).inertia G) : ℝ) +
        (Nat.card ((I ^ 3).inertia G) : ℝ) + (Nat.card ((I ^ 4).inertia G) : ℝ)) = 3 + 5
      rw [h1, h2, h3]
      norm_num
  | succ n ih =>
      rw [← Nat.add_assoc, sum_Icc_add_one, ih, h4 (3 + n + 1) (by omega)]
      push_cast
      ring

/-- The three branches of the biquadratic example, evaluated from its lower ramification orders.
The proof uses the integral partial sums that define the Hasse–Herbrand function. -/
theorem hasseHerbrandPhi_biquadratic_of_orders
    (hG : Nat.card G = 4)
    (h0 : Nat.card (I.inertia G) = 4)
    (h1 : Nat.card ((I ^ 2).inertia G) = 4)
    (h2 : Nat.card ((I ^ 3).inertia G) = 2)
    (h3 : Nat.card ((I ^ 4).inertia G) = 2)
    (h4 : ∀ k : ℕ, 4 ≤ k → Nat.card ((I ^ (k + 1)).inertia G) = 1) :
    (∀ x : ℝ, x ≤ 1 → hasseHerbrandPhi I G x = x) ∧
    (∀ x : ℝ, x ∈ Set.Icc (1 : ℝ) 3 → hasseHerbrandPhi I G x = x / 2 + 1 / 2) ∧
    (∀ x : ℝ, 3 ≤ x → hasseHerbrandPhi I G x = x / 4 + 5 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hneg : x ≤ -1
    · rw [hasseHerbrandPhi_of_le_neg_one I G x hneg, hG, h0]
      norm_num
    by_cases hnonpos : x ≤ 0
    · exact hasseHerbrandPhi_of_mem_Icc_neg_one_zero I G x ⟨(le_of_not_ge hneg), hnonpos⟩
    rw [hasseHerbrandPhi_of_mem_Icc I G 0 x (by exact ⟨by simpa using (le_of_not_ge hnonpos),
      by simpa using hx⟩)]
    rw [show (Finset.Icc 1 0 : Finset ℕ) = ∅ by decide, Finset.sum_empty]
    simp only [Nat.cast_zero, Nat.zero_add]
    change (0 + (x - 0) * (Nat.card ((I ^ 2).inertia G) : ℝ)) /
      (Nat.card (I.inertia G) : ℝ) = x
    rw [h0, h1]
    push_cast
    ring
  · intro x hx
    by_cases hlow : x ≤ 2
    · have hx₁ : x ∈ Set.Icc ((1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ) :=
        ⟨by exact_mod_cast hx.1, by norm_num; exact hlow⟩
      rw [hasseHerbrandPhi_of_mem_Icc I G 1 x hx₁, sum_Icc_add_one,
        show (Finset.Icc 1 0 : Finset ℕ) = ∅ by decide, Finset.sum_empty]
      simp only [Nat.cast_one]
      change (0 + (Nat.card ((I ^ 2).inertia G) : ℝ) + (x - 1) *
        (Nat.card ((I ^ 3).inertia G) : ℝ)) / (Nat.card (I.inertia G) : ℝ) = x / 2 + 1 / 2
      rw [h0, h1, h2]
      push_cast
      ring
    · have hx₂ : x ∈ Set.Icc ((2 : ℕ) : ℝ) ((2 : ℕ) + 1 : ℝ) :=
        ⟨by exact_mod_cast (le_of_not_ge hlow), by norm_num; exact hx.2⟩
      rw [hasseHerbrandPhi_of_mem_Icc I G 2 x hx₂, sum_Icc_add_one, sum_Icc_add_one,
        show (Finset.Icc 1 0 : Finset ℕ) = ∅ by decide, Finset.sum_empty]
      simp only [Nat.cast_ofNat]
      change (0 + (Nat.card ((I ^ 2).inertia G) : ℝ) +
        (Nat.card ((I ^ 3).inertia G) : ℝ) + (x - 2) *
        (Nat.card ((I ^ 4).inertia G) : ℝ)) / (Nat.card (I.inertia G) : ℝ) = x / 2 + 1 / 2
      rw [h0, h1, h2, h3]
      push_cast
      ring
  · intro x hx
    have hx' : 0 ≤ x := by linarith
    have hm : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    rw [hasseHerbrandPhi_of_mem_Icc I G ⌊x⌋₊ x ⟨Nat.floor_le hx', (Nat.lt_floor_add_one x).le⟩,
      sum_biquadratic_ramification_orders I G h1 h2 h3 h4 _ hm, h0]
    rw [show ⌊x⌋₊ + 2 = (⌊x⌋₊ + 1) + 1 by omega, h4 _ (by omega)]
    push_cast
    ring

end Ideal

namespace Ideal

variable {S : Type u} [CommRing S] {G : Type v} [Group G] [MulSemiringAction G S]

/-- If integers prime to 2 clear the denominators of elements of `S` over `ℤ[a]`, the congruence
test for inertia at a power of an ideal over 2 only needs to be checked on the generator `a`. -/
theorem mem_inertia_pow_iff_sub_mem_of_coprime_smul_mem_adjoin
    (P : Ideal S) (hP : (2 : S) ∈ P) (a : S)
    (hgen : ∀ x : S, ∃ m : ℤ, IsCoprime m 2 ∧ m • x ∈ Algebra.adjoin ℤ ({a} : Set S))
    (n : ℕ) (g : G) :
    g ∈ (P ^ n).inertia G ↔ g • a - a ∈ P ^ n := by
  change (∀ x : S, g • x - x ∈ P ^ n) ↔ g • a - a ∈ P ^ n
  refine ⟨fun h => h a, fun ha x => ?_⟩
  have hadj (y : S) (hy : y ∈ Algebra.adjoin ℤ ({a} : Set S)) : g • y - y ∈ P ^ n := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact ha
    | algebraMap r =>
        change MulSemiringAction.toRingHom G S g (r : S) - (r : S) ∈ P ^ n
        rw [map_intCast, sub_self]
        exact (P ^ n).zero_mem
    | add y z _ _ hy hz =>
        rw [smul_add]
        rw [show g • y + g • z - (y + z) = (g • y - y) + (g • z - z) by ring]
        exact (P ^ n).add_mem hy hz
    | mul y z _ _ hy hz =>
        rw [smul_mul']
        exact (P ^ n).mul_sub_mul_mem hy hz
  obtain ⟨m, hm, hx⟩ := hgen x
  have hmx := hadj _ hx
  change MulSemiringAction.toRingHom G S g (m • x) - m • x ∈ P ^ n at hmx
  rw [map_zsmul, ← smul_sub, zsmul_eq_mul] at hmx
  change (m : S) * (g • x - x) ∈ P ^ n at hmx
  obtain ⟨c, d, hcd⟩ := hm.pow_right (n := n)
  have h : (c : S) * (m : S) + (d : S) * (2 : S) ^ n = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : S)) hcd
  have hpow : (2 : S) ^ n ∈ P ^ n := Ideal.pow_mem_pow hP n
  have hpwx : (2 : S) ^ n * (g • x - x) ∈ P ^ n := (P ^ n).mul_mem_right _ hpow
  have hsum := (P ^ n).add_mem ((P ^ n).mul_mem_left (c : S) hmx)
    ((P ^ n).mul_mem_left (d : S) hpwx)
  rwa [← mul_assoc, ← mul_assoc, ← add_mul, h, one_mul] at hsum

end Ideal

namespace Ideal

variable {S : Type u} [CommRing S] {G : Type v} [Group G] [MulAction G S]

/-- For the four automorphisms of the biquadratic example, the three congruence depths determine
all the lower ramification groups. The exponent here is the lower index plus one. -/
theorem inertia_pow_biquadratic_of_membership (P : Ideal S) (σ τ : G)
    (hcases : ∀ g : G, g = 1 ∨ g = σ ∨ g = τ ∨ g = σ * τ)
    (hσ : ∀ n : ℕ, σ ∈ (P ^ n).inertia G ↔ n ≤ 2)
    (hτ : ∀ n : ℕ, τ ∈ (P ^ n).inertia G ↔ n ≤ 4)
    (hστ : ∀ n : ℕ, σ * τ ∈ (P ^ n).inertia G ↔ n ≤ 2) :
    (∀ n : ℕ, n ≤ 2 → (P ^ n).inertia G = ⊤) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 4 → (P ^ n).inertia G = Subgroup.zpowers τ) ∧
    (∀ n : ℕ, 5 ≤ n → (P ^ n).inertia G = ⊥) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [eq_top_iff]
    intro g _
    rcases hcases g with rfl | rfl | rfl | rfl
    · exact (P ^ n).inertia G |>.one_mem
    · exact (hσ n).2 hn
    · exact (hτ n).2 (by omega)
    · exact (hστ n).2 hn
  · intro n hn hn'
    rw [Subgroup.zpowers_eq_closure]
    apply le_antisymm
    · intro g hg
      rcases hcases g with rfl | rfl | rfl | rfl
      · exact (Subgroup.closure ({τ} : Set G)).one_mem
      · exact False.elim (by have := (hσ n).1 hg; omega)
      · exact Subgroup.subset_closure (Set.mem_singleton _)
      · exact False.elim (by have := (hστ n).1 hg; omega)
    · rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact (hτ n).2 hn'
  · intro n hn
    rw [← le_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    rcases hcases g with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (by have := (hσ n).1 hg; omega)
    · exact False.elim (by have := (hτ n).1 hg; omega)
    · exact False.elim (by have := (hστ n).1 hg; omega)

/-- The order table needed to compute the Hasse–Herbrand function. -/
theorem inertia_pow_biquadratic_orders (P : Ideal S) (σ τ : G)
    (hG : Nat.card G = 4) (hτsq : τ ^ 2 = 1) (hτne : τ ≠ 1)
    (hcases : ∀ g : G, g = 1 ∨ g = σ ∨ g = τ ∨ g = σ * τ)
    (hσ : ∀ n : ℕ, σ ∈ (P ^ n).inertia G ↔ n ≤ 2)
    (hτ : ∀ n : ℕ, τ ∈ (P ^ n).inertia G ↔ n ≤ 4)
    (hστ : ∀ n : ℕ, σ * τ ∈ (P ^ n).inertia G ↔ n ≤ 2) :
    Nat.card (P.inertia G) = 4 ∧ Nat.card ((P ^ 2).inertia G) = 4 ∧
      Nat.card ((P ^ 3).inertia G) = 2 ∧ Nat.card ((P ^ 4).inertia G) = 2 ∧
      ∀ k : ℕ, 4 ≤ k → Nat.card ((P ^ (k + 1)).inertia G) = 1 := by
  have H := inertia_pow_biquadratic_of_membership P σ τ hcases hσ hτ hστ
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf τ = 2 := orderOf_eq_prime hτsq hτne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_one, Subgroup.card_top, hG] using congrArg (fun H : Subgroup G => Nat.card H)
      (H.1 1 (by decide))
  · rw [H.1 2 le_rfl, Subgroup.card_top, hG]
  · rw [H.2.1 3 le_rfl (by decide), Nat.card_zpowers, horder]
  · rw [H.2.1 4 (by decide) le_rfl, Nat.card_zpowers, horder]
  · intro k hk
    rw [H.2.2 (k + 1) (by omega), Subgroup.card_bot]

/-- An automorphism whose congruence holds through the `d`-th ideal power has ramification
index `d` for the zero-based lower filtration. -/
theorem ramificationIndex_eq_of_inertia_pow_membership (P : Ideal S) (V : ℤ → Subgroup G)
    (hV : ∀ i : ℕ, V (i : ℤ) = (P ^ (i + 1)).inertia G)
    (g : G) (d : ℕ) (hg : ∀ n : ℕ, g ∈ (P ^ n).inertia G ↔ n ≤ d) :
    NumberField.Ramification.ramificationIndex V g = d := by
  have hset : {i : ℕ | g ∈ V (i : ℤ)} = Set.Iio d := by
    ext i
    change g ∈ V (i : ℤ) ↔ i < d
    rw [hV, hg]
    omega
  unfold NumberField.Ramification.ramificationIndex
  rw [hset]
  exact Set.ncard_Iio_nat d

end Ideal
