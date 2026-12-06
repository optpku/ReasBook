/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fin.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_1_1_Composition

/-!
# The bundled bijection layer of a chain of functions

Reusable foundation for `Ch3/Notation_3_1_1.lean` (source Notation 3.1.1, §3.1). When every arrow
`fᵢ : Aᵢ → Aᵢ₊₁` of the chain is a bijection, the composite `fₙ ∘ ⋯ ∘ f₁` is a bijection with
inverse `f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹`.

The canonical mathlib home for a chain of bijections is the bundled `Equiv` layer: `Equiv.trans`
composes bundled equivalences and `Equiv.symm_trans` computes its inverse. This module owns the
chain-level `Equiv` (`Function.compEquivChain`) and the inverse-identification formula,
restating the source's `f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹` in mathlib form. It is a genuinely distinct role from the
raw-function owner in `Ch3.Notation_3_1_1_Composition`, matching the
`Notation_3_4_2` / `Notation_3_4_2_QuoRem` split layout.
-/

@[expose] public section

universe u

namespace Function

/-- Recursion driving `compEquivChain`: compose the bundled chain of equivalences, using
`Equiv.trans` and reindexing the tail domain through `Fin.castSucc_succ`. -/
def compEquivChainAux : (n : Nat) → (φ : Fin n.succ → Type u) →
    ((i : Fin n) → φ i.castSucc ≃ φ i.succ) → (φ 0 ≃ φ (Fin.last n))
  | 0, φ, _ => Equiv.refl (φ 0)
  | k + 1, φ, f =>
      (f 0).trans (compEquivChainAux k (fun i : Fin k.succ => φ i.succ)
        (fun i : Fin k => (Equiv.cast (congrArg φ (Fin.castSucc_succ i))).trans (f i.succ)))

/-- `Function.compEquivChain φ e` is the bundled composite of the chain of equivalences
`e i : φ i.castSucc ≃ φ i.succ`, the composite bijection `fₙ ∘ ⋯ ∘ f₁` of the source. -/
def compEquivChain {n : Nat} (φ : Fin (n + 1) → Type u)
    (e : (i : Fin n) → φ i.castSucc ≃ φ i.succ) : φ 0 ≃ φ (Fin.last n) :=
  compEquivChainAux n φ e

/-- The two-`Equiv` chain family built from `e₀ : φ 0 ≃ φ 1` and `e₁ : φ 1 ≃ φ (Fin.last 2)`. -/
def compEquivChainTwoFam {φ : Fin 3 → Type u} (e₀ : φ 0 ≃ φ 1) (e₁ : φ 1 ≃ φ (Fin.last 2)) :
    (i : Fin 2) → φ i.castSucc ≃ φ i.succ :=
  fun i => by
    by_cases h : i = 0
    · subst h
      have h2 : (0 : Fin 2).succ = 1 := by decide
      rw [h2]
      exact e₀
    · have hi : i = 1 := Fin.ext (by have := i.isLt; simp_all; omega)
      subst hi
      have h1 : (1 : Fin 2).castSucc = 1 := by decide
      have h2 : (1 : Fin 2).succ = Fin.last 2 := by apply Fin.ext; simp [Fin.last]
      rw [h1, h2]
      exact e₁

/-- Single-equivalence chain: the bundle of a one-arrow chain is that equivalence. -/
theorem compEquivChain_one {φ : Fin 2 → Type u} (e : φ 0 ≃ φ (Fin.last 1)) :
    compEquivChain φ (fun i : Fin 1 => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have h2 : (0 : Fin 1).succ = Fin.last 1 := by apply Fin.ext; simp [Fin.last]
      rw [h2]
      exact e) = e :=
  sorry

/-- The two-step bundled composite is `Equiv.trans`: `f₂ ∘ f₁` is `e₀.trans e₁`. -/
theorem compEquivChain_two {φ : Fin 3 → Type u} (e₀ : φ 0 ≃ φ 1)
    (e₁ : φ 1 ≃ φ (Fin.last 2)) :
    compEquivChain φ (compEquivChainTwoFam e₀ e₁) = e₀.trans e₁ :=
  sorry

/-- Inverse-identification for a two-step chain: the inverse of the composite `f₂ ∘ f₁` is
`f₁⁻¹ ∘ f₂⁻¹`, i.e. `(e₀.trans e₁).symm = e₁.symm.trans e₀.symm`, mathlib's `Equiv.symm_trans`. -/
theorem compEquivChain_two_symm {φ : Fin 3 → Type u} (e₀ : φ 0 ≃ φ 1)
    (e₁ : φ 1 ≃ φ (Fin.last 2)) :
    (compEquivChain φ (compEquivChainTwoFam e₀ e₁)).symm = e₁.symm.trans e₀.symm :=
  sorry

/-- The reversed arrow family of a chain of equivalences: for the reversed telescope
`fun j : Fin (n + 1) => φ j.rev`, arrow `i` is the inverse `(fᵢ₊₁)⁻¹` of the source's `fᵢ₊₁`,
reindexed through `Fin.rev_castSucc`/`Fin.rev_succ`. It is the concrete data used by
`compEquivChain_symm` to spell out `f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹`. -/
def compEquivChainRevFam {n : Nat} (φ : Fin (n + 1) → Type u)
    (e : (i : Fin n) → φ i.castSucc ≃ φ i.succ) :
    (i : Fin n) → (fun j : Fin (n + 1) => φ j.rev) i.castSucc
      ≃ (fun j : Fin (n + 1) => φ j.rev) i.succ :=
  fun i =>
    (Equiv.cast (congrArg φ (Fin.rev_castSucc i)) : φ i.castSucc.rev ≃ φ i.rev.succ).trans
      ((e i.rev).symm.trans
        (Equiv.cast (congrArg φ (Fin.rev_succ i).symm) : φ i.rev.castSucc ≃ φ i.succ.rev))

/-- General `n`-ary inverse clause: the inverse of the composite `fₙ ∘ ⋯ ∘ f₁` is
`f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹`. Over the bundled equivalence chain `Function.compEquivChain φ e`, the reversed
chain of inverses is `Function.compEquivChain (fun j => φ j.rev) (compEquivChainRevFam φ e)`, and
the source's `f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹` is exactly its inverse. -/
theorem compEquivChain_symm {n : Nat} (φ : Fin (n + 1) → Type u)
    (e : (i : Fin n) → φ i.castSucc ≃ φ i.succ) :
    (compEquivChain φ e).symm
      = (Equiv.cast (congrArg φ (Fin.rev_zero n).symm) : φ (Fin.last n) ≃ φ (Fin.rev 0)).trans
          ((compEquivChain (fun i : Fin (n + 1) => φ i.rev) (compEquivChainRevFam φ e)).trans
            (Equiv.cast (congrArg φ (Fin.rev_last n)) : φ (Fin.last n).rev ≃ φ 0)) :=
  sorry

/-- Companion to `compEquivChain_symm`: the inverse computed there really inverts the composite,
i.e. `(fₙ ∘ ⋯ ∘ f₁)⁻¹` applied to `(fₙ ∘ ⋯ ∘ f₁) x` returns `x`. -/
theorem compEquivChain_symm_apply {n : Nat} (φ : Fin (n + 1) → Type u)
    (e : (i : Fin n) → φ i.castSucc ≃ φ i.succ) (x : φ 0) :
    (compEquivChain φ e).symm ((compEquivChain φ e) x) = x :=
  sorry

end Function
