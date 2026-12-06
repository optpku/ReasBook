/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Function.Defs
public import Mathlib.Logic.Equiv.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_1_1_Composition
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_1_1_Comparison

/-!
# Notation 3.1.1: composition of functions and its associativity

Source Notation 3.1.1 (§3.1). Composition of functions is associative: for
`f : A → B`, `g : B → C`, `h : C → D` one has `(h ∘ g) ∘ f = h ∘ (g ∘ f)`, so `h ∘ g ∘ f` is
unambiguous. More generally a chain `fᵢ : Aᵢ → Aᵢ₊₁` (`i = 1, …, n`, `n ≥ 2`) has an unambiguous
composite `fₙ ∘ ⋯ ∘ f₁`; if every `fᵢ` is a bijection then so is the composite, with inverse
`f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹`.

Clause (1) below is a thin bridge to mathlib's binary associativity `Function.comp_assoc`, and
clause (2) is the adjoining binary inverse law, `Equiv.symm_trans`. The genuinely new object, the
`n`-ary heterogeneous composite `fₙ ∘ ⋯ ∘ f₁`, is owned by `Function.compChain` /
`Function.compChainConst` in `Ch3.Notation_3_1_1_Composition`; clauses (3)–(4) exhibit its binary
and ternary instances as `g ∘ f` and `h ∘ g ∘ f`. Clause (5) is the bijection clause over
`Function.compChain`, and the bundled inverse-reversal form `f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹` is owned by
`Function.compEquivChain` in `Ch3.Notation_3_1_1_Comparison` (clause (6)).
-/

@[expose] public section

universe u

namespace Ch3

/-- Notation 3.1.1 (1): composition of functions is associative; for `f : A → B`, `g : B → C` and
`h : C → D` one has `(h ∘ g) ∘ f = h ∘ (g ∘ f)`, which is why `h ∘ g ∘ f` is unambiguous. This is
the source's literal equality, a thin bridge to mathlib's `Function.comp_assoc`. -/
theorem comp_assoc {A B C D : Type u} (f : A → B) (g : B → C) (h : C → D) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) :=
  Function.comp_assoc h g f

/-- Notation 3.1.1 (2): the binary inverse law adjoining the associativity clause: for bijections
`f : A → B` and `g : B → C` one has `(g ∘ f)⁻¹ = f⁻¹ ∘ g⁻¹`. Stated on mathlib's bundled bijection
`Equiv`, where `e.trans e'` is `e' ∘ e`: `(e.trans e').symm = e'.symm.trans e.symm`, i.e.
`Equiv.symm_trans`. -/
theorem comp_symm {A B C : Type u} (e : A ≃ B) (e' : B ≃ C) :
    (e.trans e').symm = e'.symm.trans e.symm :=
  Equiv.symm_trans e e'

/-- Notation 3.1.1 (3): the two-arrow instance of the unambiguous `n`-ary composite `fₙ ∘ ⋯ ∘ f₁`
is mathlib's binary composition `g ∘ f`. -/
theorem compChain_two (α : Type u) (f g : α → α) :
    Function.compChainConst 2 α (fun i : Fin 2 ↦ if i = 0 then f else g) = g ∘ f :=
  Function.compChainConst_two α f g

/-- Notation 3.1.1 (4): the three-arrow instance of the unambiguous `n`-ary composite
`fₙ ∘ ⋯ ∘ f₁` is `h ∘ g ∘ f`, matching the source's `h ∘ g ∘ f` (the clause (1) associativity
pattern). -/
theorem compChain_three (α : Type u) (f g h : α → α) :
    Function.compChainConst 3 α
        (fun i : Fin 3 ↦ if (i : Nat) = 0 then f else if (i : Nat) = 1 then g else h)
      = h ∘ g ∘ f :=
  Function.compChainConst_three α f g h

/-- Notation 3.1.1 (5): if each `fᵢ : Aᵢ → Aᵢ₊₁` of the chain is a bijection then so is the
composite `fₙ ∘ ⋯ ∘ f₁`, stated over the heterogeneous type telescoping `φ : Fin (n + 1) → Type u`
as `Function.Bijective (Function.compChain φ f)`. -/
theorem compChain_bijective {n : Nat} (φ : Fin (n + 1) → Type u)
    (f : (i : Fin n) → φ i.castSucc → φ i.succ)
    (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (Function.compChain φ f) :=
  Function.compChain_bijective φ f hf

/-- Notation 3.1.1 (6): the inverse of the composite `fₙ ∘ ⋯ ∘ f₁` is `f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹`. Stated
for the general chain of bijections `fᵢ : Aᵢ → Aᵢ₊₁` over the type telescoping
`φ : Fin (n + 1) → Type u`, the reversed chain of inverses is
`Function.compEquivChain (fun j ↦ φ j.rev) (Function.compEquivChainRevFam φ e)`, whose inverse is
`(Function.compEquivChain φ e).symm`; this is the source's `f₁⁻¹ ∘ ⋯ ∘ fₙ⁻¹`. -/
theorem compChain_symm {n : Nat} (φ : Fin (n + 1) → Type u)
    (e : (i : Fin n) → φ i.castSucc ≃ φ i.succ) :
    (Function.compEquivChain φ e).symm
      = (Equiv.cast (congrArg φ (Fin.rev_zero n).symm) : φ (Fin.last n) ≃ φ (Fin.rev 0)).trans
          ((Function.compEquivChain (fun i : Fin (n + 1) ↦ φ i.rev)
              (Function.compEquivChainRevFam φ e)).trans
            (Equiv.cast (congrArg φ (Fin.rev_last n)) : φ (Fin.last n).rev ≃ φ 0)) :=
  Function.compEquivChain_symm φ e

-- Canonical Lean anchors for the item: the composition operator `∘` (`Function.comp`), its
-- associativity, the composition of bijections, the bundled equivalence layer and its inverse law,
-- and the reusable `n`-ary chain owners.
#check Function.comp
#check Function.comp_assoc
#check Function.Bijective.comp
#check Equiv.trans
#check Equiv.symm_trans
#check Function.compChain
#check Function.compChain_bijective
#check Function.compChainConst
#check Function.compChainConst_two
#check Function.compChainConst_three
#check Function.compChainConst_eq_iterate
#check Function.compEquivChain
#check Function.compEquivChainRevFam
#check Function.compEquivChain_symm
#check Function.compEquivChain_two_symm

end Ch3

end
