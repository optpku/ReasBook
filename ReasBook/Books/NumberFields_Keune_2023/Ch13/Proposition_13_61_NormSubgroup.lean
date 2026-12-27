/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors ComplexConjugate
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
/-- The units congruent to one modulo the full modulus. -/
def oneModUnitSubgroup (𝔪 : Modulus K) : Subgroup Kˣ :=
  𝔪.oneModSubgroup

/-- Membership in `K^1_𝔪`: a unit `α` of `K` lies in `oneModUnitSubgroup 𝔪` exactly when
`α ≡ 1 mod 𝔭^{n_𝔭}` for every prime `𝔭` with `v_𝔭(𝔪₀) > 0` and `α` is positive at every real
place contained in `𝔪_∞`. -/
theorem mem_oneModUnitSubgroup_iff (𝔪 : Modulus K) {α : Kˣ} :
    α ∈ 𝔪.oneModUnitSubgroup ↔
      (∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
        p.valuation K ((α : K) - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))) ∧
      (∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (α : K)) := Iff.rfl

/-- The defining conditions of `K^1_𝔪` exposed together: `oneModUnitSubgroup 𝔪` consists of the
units congruent to `1` modulo `𝔪₀` that are positive at the real places in `𝔪_∞`. -/
theorem mem_oneModUnitSubgroup (𝔪 : Modulus K) {α : Kˣ} :
    α ∈ 𝔪.oneModUnitSubgroup ↔
      𝔪.unitCongruentOneModuloFinitePart α ∧
        (∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
          0 < v.embedding_of_isReal hv (α : K)) := Iff.rfl

/-- Dropping the archimedean conditions leaves the finite congruences. -/
theorem oneModUnitSubgroup_le_oneModSubgroupFinitePart (𝔪 : Modulus K) :
    𝔪.oneModUnitSubgroup ≤ 𝔪.oneModSubgroupFinitePart :=
  fun _ hα ↦ (mem_oneModSubgroupFinitePart_iff 𝔪).mpr hα.1

theorem normUnit_oneModUnitSubgroup_apply (𝔪 : Modulus K) (α : Lˣ) :
    (((Units.map (Algebra.norm K)) α : Kˣ) : K) = Algebra.norm K (α : L) := rfl

theorem normUnit_unitCongruentOneModuloFinitePart (𝔪 : Modulus K) {α : Lˣ}
    (hα : (𝔪.induce L).unitCongruentOneModuloFinitePart α) :
    𝔪.unitCongruentOneModuloFinitePart ((Units.map (Algebra.norm K)) α) :=
  normUnit_congruence_core 𝔪 hα

theorem normUnit_pos_at_infinitePart (𝔪 : Modulus K) {α : Lˣ}
    (hα : ∀ w ∈ (𝔪.induce L).infinitePart, ∀ hw : w.IsReal,
      0 < w.embedding_of_isReal hw (α : L)) :
    ∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
      0 < v.embedding_of_isReal hv (((Units.map (Algebra.norm K)) α : Kˣ) : K) :=
  normUnit_realPos_core 𝔪 hα

theorem norm_mem_oneModUnitSubgroup (𝔪 : Modulus K) {α : Lˣ}
    (hα : α ∈ (𝔪.induce L).oneModUnitSubgroup) :
    (Units.map (Algebra.norm K)) α ∈ 𝔪.oneModUnitSubgroup  := by
  exact ⟨normUnit_unitCongruentOneModuloFinitePart 𝔪 hα.1,
    normUnit_pos_at_infinitePart 𝔪 hα.2⟩

theorem map_norm_oneModUnitSubgroup_le (𝔪 : Modulus K) :
    ((𝔪.induce L).oneModUnitSubgroup : Subgroup Lˣ).map ((Units.map (Algebra.norm K))) ≤ 𝔪.oneModUnitSubgroup := by
  rintro _ ⟨α,hα,rfl⟩
  exact norm_mem_oneModUnitSubgroup 𝔪 hα

end Modulus

end NumberField
