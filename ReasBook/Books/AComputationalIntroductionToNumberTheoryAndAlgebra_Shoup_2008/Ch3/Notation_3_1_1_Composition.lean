/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Function.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fin.Basic

/-!
# Iterated composition of a chain of functions

Reusable foundation for `Ch3/Notation_3_1_1.lean` (source Notation 3.1.1, §3.1). The source records
that composition of functions is associative, so that `h ∘ g ∘ f` is unambiguous, and that more
generally a chain `fᵢ : Aᵢ → Aᵢ₊₁` (`i = 1, …, n`, `n ≥ 2`) has a well-defined composite
`fₙ ∘ ⋯ ∘ f₁`; if every `fᵢ` is a bijection then so is the composite, with inverse
`f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹`.

mathlib already owns the binary case (`Function.comp`, `Function.comp_assoc`) and the homogeneous
iterate (`Function.iterate`, `f^[n]`). It has no owner for the **heterogeneous** `n`-ary composition
along a type telescoping, which is the genuinely new object at this label. This module owns it:

* `Function.compChain φ f` — the composite `φ 0 → φ (Fin.last n)` of the chain
  `f i : φ i.castSucc → φ i.succ`, for `φ : Fin (n + 1) → Sort u`;
* `Function.compChainConst` — the homogeneous special case over a fixed `α`, together with the
  bridges `compChainConst_two` (to `Function.comp`) and `compChainConst_eq_iterate` (to `f^[n]`);
* `Function.compChainConst_bijective`/`_injective`/`_surjective` — the bijection clause.

Later consumers performing Chapter-3 permutation/bijection arguments import this module directly.
-/

@[expose] public section

universe u

namespace Function

/-- Recursion driving `compChain`: peel off the leftmost arrow and compose the remaining tail
against it. -/
def compChainAux : (n : Nat) → (φ : Fin n.succ → Sort u) →
    ((i : Fin n) → φ i.castSucc → φ i.succ) → φ 0 → φ (Fin.last n)
  | 0, _, _, x => x
  | k + 1, φ, f, x =>
      compChainAux k (fun i : Fin k.succ => φ i.succ)
        (fun i : Fin k =>
          (f i.succ) ∘ (Fin.castSucc_succ i ▸ id : φ i.castSucc.succ → φ i.succ.castSucc))
        (f 0 x)

/-- `Function.compChain φ f` is the composite `fₙ ∘ ⋯ ∘ f₁` of the chain of functions
`f i : φ i.castSucc → φ i.succ` along the type telescoping `φ : Fin (n + 1) → Sort u` (the source's
`fᵢ : Aᵢ → Aᵢ₊₁`). Its value sends `φ 0` (the source's `A₁`) to `φ (Fin.last n)`
(the source's `Aₙ₊₁`). -/
def compChain {n : Nat} (φ : Fin (n + 1) → Sort u)
    (f : (i : Fin n) → φ i.castSucc → φ i.succ) : φ 0 → φ (Fin.last n) :=
  compChainAux n φ f

/-- `Function.compChainConst n α f` is the composite of the homogeneous chain of endofunctions
`f i : α → α`, the special case in which the source's objects `Aᵢ` are all the same `α`. -/
def compChainConst (n : Nat) (α : Sort u) (f : Fin n → α → α) : α → α :=
  compChain (fun _ : Fin (n + 1) => α) f

/-- The unfolding equation for `compChain`: its value at `x₀ : φ 0` is the recursive application of
the arrows, i.e. the source's `(fₙ ∘ ⋯ ∘ f₁) x₀`. -/
theorem compChain_apply {n : Nat} (φ : Fin (n + 1) → Sort u)
    (f : (i : Fin n) → φ i.castSucc → φ i.succ) (x₀ : φ 0) :
    compChain φ f x₀ = compChainAux n φ f x₀ :=
  sorry

/-- Single-arrow chain: the composite of a one-arrow chain is that arrow. This is the source's
`n = 1` boundary of `fₙ ∘ ⋯ ∘ f₁`. -/
theorem compChain_one {φ : Fin 2 → Sort u} (f : φ 0 → φ (Fin.last 1)) :
    compChain φ (fun i : Fin 1 => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have h2 : (0 : Fin 1).succ = Fin.last 1 := by apply Fin.ext; simp [Fin.last]
      rw [h2]
      exact f) = f :=
  sorry

/-- Homogeneous chain of a single endofunction is that endofunction (`= f^[1]`). -/
theorem compChainConst_one (α : Sort u) (f : α → α) :
    compChainConst 1 α (fun _ : Fin 1 => f) = f :=
  sorry

/-- Homogeneous chain of two endofunctions is mathlib's binary composition: `g ∘ f`. -/
theorem compChainConst_two (α : Sort u) (f g : α → α) :
    compChainConst 2 α (fun i : Fin 2 => if i = 0 then f else g) = g ∘ f :=
  sorry

/-- Homogeneous chain of three endofunctions is `h ∘ g ∘ f`, matching the source's `h ∘ g ∘ f`. -/
theorem compChainConst_three (α : Sort u) (f g h : α → α) :
    compChainConst 3 α
        (fun i : Fin 3 => if (i : Nat) = 0 then f else if (i : Nat) = 1 then g else h)
      = h ∘ g ∘ f :=
  sorry

/-- A homogeneous chain all of whose arrows agree with `g` is mathlib's iterate `g^[n]`
(`Function.iterate`). This is the source's `fⁿ` special case. -/
theorem compChainConst_eq_iterate (n : Nat) (α : Sort u) (f : Fin n → α → α) (g : α → α)
    (hf : ∀ i, f i = g) : compChainConst n α f = g^[n] :=
  sorry

/-- Heterogeneous bijection clause: if every arrow `f i : φ i.castSucc → φ i.succ` of the chain is
a bijection then so is the composite `fₙ ∘ ⋯ ∘ f₁` over the type telescoping
`φ : Fin (n + 1) → Type u`. This is the source clause for `fᵢ : Aᵢ → Aᵢ₊₁`; the homogeneous
`compChainConst_bijective` below is its specialization via the constant telescoping
`fun _ ↦ α`. -/
theorem compChain_bijective {n : Nat} (φ : Fin (n + 1) → Type u)
    (f : (i : Fin n) → φ i.castSucc → φ i.succ)
    (hf : ∀ i, Bijective (f i)) : Bijective (compChain φ f) :=
  sorry

/-- Homogeneous bijection clause: if every arrow of the chain is a bijection then so is the
composite `fₙ ∘ ⋯ ∘ f₁`. This is the constant-telescoping specialization of the heterogeneous
`compChain_bijective`. -/
theorem compChainConst_bijective (n : Nat) (α : Type u) (f : Fin n → α → α)
    (hf : ∀ i, Bijective (f i)) : Bijective (compChainConst n α f) :=
  sorry

/-- Homogeneous injectivity clause: if every arrow of the chain is injective then so is the
composite. -/
theorem compChainConst_injective (n : Nat) (α : Type u) (f : Fin n → α → α)
    (hf : ∀ i, Injective (f i)) : Injective (compChainConst n α f) :=
  sorry

/-- Homogeneous surjectivity clause: if every arrow of the chain is surjective then so is the
composite. -/
theorem compChainConst_surjective (n : Nat) (α : Type u) (f : Fin n → α → α)
    (hf : ∀ i, Surjective (f i)) : Surjective (compChainConst n α f) :=
  sorry

end Function
