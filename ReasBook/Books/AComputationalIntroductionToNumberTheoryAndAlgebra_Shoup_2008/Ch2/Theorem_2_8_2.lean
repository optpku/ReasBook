/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_8_2_MthPowers
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Power lifting from a coprime exponent in `Z_n^*`

Source: Shoup, *Computational Introduction to Number Theory and Algebra*, Theorem 2.17, carried
under the item label `Theorem 2.8.2`.

Let `n` be a positive integer. For each unit `α ∈ Z_n^* = (ZMod n)ˣ` and all integers `ℓ, m` with
`gcd(ℓ, m) = 1`, if `α^ℓ ∈ (Z_n^*)^m` then `α ∈ (Z_n^*)^m`.

The set `(Z_n^*)^m` of `m`th powers is the existing owner `ZMod.Units.mthPowers n m`, the range of
the `m`th-power endomorphism of the unit group. The coprimality condition `gcd(ℓ, m) = 1` is
`IsCoprime ℓ m`, which over `ℤ` is the Bézout condition `∃ s t, ℓ * s + m * t = 1` used in the
source proof. The reusable general-commutative-group form (the source notes in Section 6 that the
same argument works for an arbitrary abelian group) lives in `Theorem_2_8_2_MthPowers.lean`.
-/

namespace ZMod.Units

/-- Theorem 2.8.2 (Shoup, Theorem 2.17): let `n` be a positive integer; for every unit
`α ∈ Z_n^*` and all `ℓ, m ∈ ℤ` with `IsCoprime ℓ m` (the source's `gcd(ℓ, m) = 1`), if the `ℓ`th
power of `α` lies in the set `(Z_n^*)^m` of `m`th powers, then `α` itself lies in `(Z_n^*)^m`. -/
public theorem zpow_mem_mthPowers_of_isCoprime {n : ℕ} (hn : 0 < n) {ℓ m : ℤ} (h : IsCoprime ℓ m)
    {α : (ZMod n)ˣ} (hα : α ^ ℓ ∈ ZMod.Units.mthPowers n m) :
    α ∈ ZMod.Units.mthPowers n m :=
  by
    change ∃ β : (ZMod n)ˣ, β ^ m = α ^ ℓ at hα
    change ∃ β : (ZMod n)ˣ, β ^ m = α
    obtain ⟨s, t, hst⟩ := h
    obtain ⟨β, hβ⟩ := hα
    refine ⟨β ^ s * α ^ t, ?_⟩
    calc
      (β ^ s * α ^ t) ^ m = (β ^ m) ^ s * α ^ (t * m) := by
        simp only [mul_zpow, ← zpow_mul]
        rw [mul_comm s m]
      _ = α ^ (s * ℓ + t * m) := by rw [hβ, ← zpow_mul, zpow_add, mul_comm ℓ s]
      _ = α := by rw [hst, zpow_one]

/-- The two-directional companion to Theorem 2.8.2: for a positive integer `n`, a unit
`α ∈ Z_n^*`, and coprime `ℓ, m ∈ ℤ`, membership of `α^ℓ` in `(Z_n^*)^m` is equivalent to
membership of `α` in `(Z_n^*)^m`. The forward direction is the theorem; the reverse direction is
closure of `(Z_n^*)^m` under `ℓ`th powers. -/
public theorem zpow_mem_mthPowers_iff_of_isCoprime {n : ℕ} (hn : 0 < n) {ℓ m : ℤ} (h : IsCoprime ℓ m)
    {α : (ZMod n)ˣ} :
    α ^ ℓ ∈ ZMod.Units.mthPowers n m ↔ α ∈ ZMod.Units.mthPowers n m :=
  by
    refine ⟨zpow_mem_mthPowers_of_isCoprime hn h, ?_⟩
    change (∃ β : (ZMod n)ˣ, β ^ m = α) → ∃ β : (ZMod n)ˣ, β ^ m = α ^ ℓ
    rintro ⟨β, rfl⟩
    exact ⟨β ^ ℓ, by rw [← zpow_mul, ← zpow_mul, mul_comm ℓ m]⟩

end ZMod.Units

-- Canonical vocabulary and anchors used by `Theorem 2.8.2`.
#check ZMod
#check ZMod.Units.mthPowers
#check ZMod.Units.mem_mthPowers
#check zpowGroupHom
#check MonoidHom.mrange
#check IsCoprime
#check pow_mem_range_pow_of_coprime
#check ZMod.Units.zpow_mem_mthPowers_of_isCoprime
#check ZMod.Units.zpow_mem_mthPowers_iff_of_isCoprime
