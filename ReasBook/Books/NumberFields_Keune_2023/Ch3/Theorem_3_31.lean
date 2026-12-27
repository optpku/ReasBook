/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Theorem 3.16 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

theorem ramificationIdxIn_eq_of_dvd {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K] {p r m₀ : ℕ}
    [Fact p.Prime] (hm : m = p ^ r * m₀) (hm₀ : ¬ p ∣ m₀) (hr : 0 < r) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).ramificationIdxIn (𝓞 K) = p ^ (r - 1) * (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq m (p := p) (m := m₀) (k := k) K hm hm₀

theorem inertiaDegIn_eq_of_dvd {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K] {p r m₀ : ℕ}
    [Fact p.Prime] (hm : m = p ^ r * m₀) (hm₀ : ¬ p ∣ m₀) (hr : 0 < r) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 K) = orderOf (p : ZMod m₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact IsCyclotomicExtension.Rat.inertiaDegIn_eq m (p := p) (m := m₀) (k := k) K hm hm₀

theorem ramificationIdxIn_eq_totient {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    {p r m₀ : ℕ} [Fact p.Prime] (hm : m = p ^ r * m₀) (hm₀ : ¬ p ∣ m₀) (hr : 0 < r) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).ramificationIdxIn (𝓞 K) = Nat.totient (p ^ r) := by
  rw [Nat.totient_prime_pow (Fact.out : p.Prime) hr]
  exact NumberField.ramificationIdxIn_eq_of_dvd (K := K) hm hm₀ hr

theorem inertiaDegIn_eq_orderOf_unitOfCoprime {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    {p r m₀ : ℕ} [Fact p.Prime] (hm : m = p ^ r * m₀) (hm₀ : ¬ p ∣ m₀) (hr : 0 < r) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 K) = orderOf (ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm₀)) := by
  rw [NumberField.inertiaDegIn_eq_of_dvd (K := K) hm hm₀ hr]
  let u := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm₀)
  have hu : (↑u : ZMod m₀) = (p : ZMod m₀) := by
    rfl
  change orderOf (p : ZMod m₀) = orderOf u
  rw [← hu]
  exact orderOf_units

theorem cyclotomic_ramificationIdxIn_and_inertiaDegIn {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ K] {p r m₀ : ℕ} [Fact p.Prime]
    (hm : m = p ^ r * m₀) (hm₀ : ¬ p ∣ m₀) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).ramificationIdxIn (𝓞 K) = Nat.totient (p ^ r) ∧
    (Ideal.span ({(p : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 K) = orderOf (p : ZMod m₀) := by
  by_cases hr : r = 0
  · have h : m = m₀ := by simpa [hr] using hm
    subst m₀
    constructor
    · simpa [hr, Nat.totient_one] using
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m := m) p K hm₀
    · exact IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := m) p K hm₀
  · exact ⟨NumberField.ramificationIdxIn_eq_totient (K := K) hm hm₀ (Nat.pos_of_ne_zero hr),
      NumberField.inertiaDegIn_eq_of_dvd (K := K) hm hm₀ (Nat.pos_of_ne_zero hr)⟩

end NumberField
