/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.DedekindDomain.SInteger

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

def nthRootSUnitsAdjoin (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {x : AlgebraicClosure K |
    ∃ a : Set.unit S K, x ^ n = algebraMap K (AlgebraicClosure K) ((a : Kˣ) : K)}

/-- The generators of `K(ⁿ√(K^S))` lie in it: for an `S`-unit `a` and any `n`-th root `x` of the
image of `a` in `AlgebraicClosure K`, the element `x` belongs to `nthRootSUnitsAdjoin n S`. -/
theorem mem_nthRootSUnitsAdjoin_of_pow_eq (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K)))
    {x : AlgebraicClosure K} {a : Set.unit S K}
    (hx : x ^ n = algebraMap K (AlgebraicClosure K) ((a : Kˣ) : K)) :
    x ∈ nthRootSUnitsAdjoin n S :=
  IntermediateField.subset_adjoin K _ ⟨a, hx⟩

theorem nthRootSUnitsAdjoin_le_iff (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K)))
    (F : IntermediateField K (AlgebraicClosure K)) :
    nthRootSUnitsAdjoin n S ≤ F ↔
      ∀ x : AlgebraicClosure K,
        (∃ a : Set.unit S K, x ^ n = algebraMap K (AlgebraicClosure K) ((a : Kˣ) : K)) →
          x ∈ F :=
  IntermediateField.adjoin_le_iff.trans ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩

structure IsNthRootSUnitsExtension (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K)))
    (E : Type u) [Field E] [Algebra K E] : Prop where
  /-- Every `S`-unit of `K` has an `n`-th root in `E`. -/
  exists_pow_eq : ∀ a : Set.unit S K, ∃ x : E, x ^ n = algebraMap K E ((a : Kˣ) : K)
  /-- `E` is generated over `K` by the `n`-th roots of the `S`-units. -/
  adjoin_eq_top : IntermediateField.adjoin K {x : E |
    ∃ a : Set.unit S K, x ^ n = algebraMap K E ((a : Kˣ) : K)} = ⊤

attribute [mk_iff] IsNthRootSUnitsExtension

theorem isNthRootSUnitsExtension_nthRootSUnitsAdjoin (n : ℕ) (hn : 0 < n)
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsNthRootSUnitsExtension n S (nthRootSUnitsAdjoin n S) := by
  let E := nthRootSUnitsAdjoin n S
  constructor
  · intro a
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure K) ((a : Kˣ) : K)) hn
    exact ⟨⟨x,mem_nthRootSUnitsAdjoin_of_pow_eq n S (a := a) hx⟩,Subtype.ext hx⟩
  · apply IntermediateField.map_injective E.val
    apply le_antisymm (IntermediateField.map_mono _ le_top)
    rw [show (⊤ : IntermediateField K E).map E.val = E from
      IntermediateField.lift_top K E]
    apply (nthRootSUnitsAdjoin_le_iff n S _).mpr
    rintro x ⟨a,hx⟩
    let y : E := ⟨x,mem_nthRootSUnitsAdjoin_of_pow_eq n S (a := a) hx⟩
    exact ⟨y,IntermediateField.subset_adjoin K _ ⟨a,Subtype.ext hx⟩,rfl⟩

end NumberField
