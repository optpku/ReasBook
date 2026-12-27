/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Remark_16_63_Compare
public import NumberFields_Keune_2023.Ch16.Definition_16_34_HilbertSymbolAtPrime
public import NumberFields_Keune_2023.Ch16.Theorem_16_25
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Lemma 16.38 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField WithZero
open IsDedekindDomain

universe u

namespace NumberField

set_option backward.isDefEq.respectTransparency false

/-- The power residue symbol of an integer outside `p` is specified by reduction
modulo `p`. Such an integer is a unit in the residue field, even when it is not a
unit in the global integer ring. -/
def IsPowerResidueValue {K : Type u} [Field K] [NumberField K]
    (n : ℕ) (p : HeightOneSpectrum (𝓞 K)) (α : 𝓞 K)
    (s : rootsOfUnity n (𝓞 K)) : Prop :=
  Ideal.Quotient.mk p.asIdeal ((s : (𝓞 K)ˣ) : 𝓞 K) =
    Ideal.Quotient.mk p.asIdeal α ^ ((Ideal.absNorm p.asIdeal - 1) / n)

/-- Reduction identifies the unique power-residue value when `K` contains `μ_n`
and the prime divides neither the order nor the numerator. -/
theorem existsUnique_powerResidueValue {K : Type u} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : HeightOneSpectrum (𝓞 K)) (α : 𝓞 K)
    (hn : (n : 𝓞 K) ∉ p.asIdeal) (hα : α ∉ p.asIdeal) :
    ∃! s : rootsOfUnity n (𝓞 K), IsPowerResidueValue n p α s := by
  exact NFResiduePower.lift_unique hζ p α hn hα

/-- The power residue symbol on the full domain of integers prime to the place. -/
noncomputable def powerResidueValue {K : Type u} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : HeightOneSpectrum (𝓞 K)) (α : 𝓞 K)
    (hn : (n : 𝓞 K) ∉ p.asIdeal) (hα : α ∉ p.asIdeal) : rootsOfUnity n (𝓞 K) :=
  Classical.choose (existsUnique_powerResidueValue hζ p α hn hα).exists

set_option maxHeartbeats 1800000 in

theorem hilbertSymbol_eq_powerResidueValue_pow_order
    {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : HeightOneSpectrum (𝓞 K)) (v : FinitePlace K)
    (hv : v.maximalIdeal = p)
    [Algebra (adicCompletionAt v) E] [IsScalarTower K (adicCompletionAt v) E]
    [FiniteDimensional (adicCompletionAt v) E] [IsAbelianGalois (adicCompletionAt v) E]
    [ValuativeRel (adicCompletionAt v)] [IsNonarchimedeanLocalField (adicCompletionAt v)]
    [(Valued.v : Valuation (adicCompletionAt v) ℤᵐ⁰).Compatible]
    (S : HilbertSymbolAtPrime K E n v)
    (ψ : (T : Type u) → [Field T] → [Algebra (adicCompletionAt v) T] →
      [FiniteDimensional (adicCompletionAt v) T] → [IsAbelianGalois (adicCompletionAt v) T] →
      (adicCompletionAt v)ˣ →* Gal(T/(adicCompletionAt v)))
    (hψ : LocalField.IsArtinFamily (adicCompletionAt v) ψ)
    (hArtin : ∀ x : (adicCompletionAt v)ˣ, S.localSymbol.artin x = ψ E x)
    (α β : 𝓞 K) (hα0 : (α : K) ≠ 0) (hβ0 : (β : K) ≠ 0)
    (hcop : IsCoprime α β) (hn : (n : 𝓞 K) ∉ p.asIdeal) (hα : α ∉ p.asIdeal) :
    ∃! s : rootsOfUnity n (𝓞 K),
      algebraMap (𝓞 K) E ((s : (𝓞 K)ˣ) : 𝓞 K) =
        S.toFun (Units.mk0 (β : K) hβ0) (Units.mk0 (α : K) hα0) ∧
      s = powerResidueValue hζ p α hn hα ^ (-WithZero.log (p.intValuation β)).toNat := by
  subst p
  let p := v.maximalIdeal
  let s := powerResidueValue hζ p α hn hα
  let k := (-WithZero.log (p.intValuation β)).toNat
  have hs : IsPowerResidueValue n p α s :=
    Classical.choose_spec (existsUnique_powerResidueValue hζ p α hn hα).exists
  refine ⟨s ^ k,⟨?_,rfl⟩,fun _ h => h.2⟩
  let a := Units.mk0 (β:K) hβ0
  let b := Units.mk0 (α:K) hα0
  rw [S.toFun_eq]
  have ht := NFResiduePower.compare p E S.localSymbol ψ hψ hArtin hζ α β hn hα
    (adicCompletionAt.embeddedUnit v a) (adicCompletionAt.embeddedUnit v b)
    (by rfl) (by rfl) s hs
  refine Eq.trans ?_ ht.symm
  change algebraMap (𝓞 K) E (((s:(𝓞 K)ˣ):𝓞 K)^k) = _
  rw [map_pow,IsScalarTower.algebraMap_apply (𝓞 K) K E,
      IsScalarTower.algebraMap_apply K (adicCompletionAt v) E]
  rfl

end NumberField
