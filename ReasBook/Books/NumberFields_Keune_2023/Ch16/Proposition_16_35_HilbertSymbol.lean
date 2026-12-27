/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Field.Basic

@[expose] public section

universe u

structure HilbertSymbol (F E : Type u) [Field F] [Field E] [Algebra F E] (n : ℕ) where
  /-- The pairing `(α, β) ↦ (α, β)_n` of the Hilbert symbol, sending units `α β : Fˣ` to the
  element `ϑ_F^(∗)(α)(ⁿ√β) / ⁿ√β` of `E`. -/
  toFun : Fˣ → Fˣ → E

  artin : Fˣ → E ≃ₐ[F] E
  /-- A chosen `n`-th root `ⁿ√β` of each unit `β : Fˣ`, lying in the ambient field `E`. -/
  root : Fˣ → E
  /-- The chosen root `root β` is indeed an `n`-th root of `β`:
  `root β ^ n = algebraMap F E β`. -/
  root_pow : ∀ β, root β ^ n = algebraMap F E β
  /-- The defining formula of the Hilbert symbol: `toFun α β` is the quotient
  `artin α (root β) / root β` of the image of the chosen root under the Artin map. -/
  toFun_eq : ∀ α β, toFun α β = artin α (root β) / root β

namespace HilbertSymbol

variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- Construction of the `n`-th Hilbert symbol on `F` from its real data: an Artin map
`σ : Fˣ → E ≃ₐ[F] E` and a root family `r : Fˣ → E` satisfying the root law
`r β ^ n = algebraMap F E β`; the pairing is then defined by `(α, β) ↦ σ α (r β) / r β`. -/
def ofArtin (σ : Fˣ → E ≃ₐ[F] E) (r : Fˣ → E) (hr : ∀ β, r β ^ n = algebraMap F E β) :
    HilbertSymbol F E n where
  toFun := fun α β ↦ σ α (r β) / r β
  artin := σ
  root := r
  root_pow := hr
  toFun_eq := fun _ _ ↦ rfl

/-- The value of the Hilbert symbol `ofArtin σ r hr` is the defining quotient
`σ α (r β) / r β` of the image of the chosen root `r β` under the Artin map `σ`. -/
theorem ofArtin_apply (σ : Fˣ → E ≃ₐ[F] E) (r : Fˣ → E)
    (hr : ∀ β, r β ^ n = algebraMap F E β) (α β : Fˣ) :
    (ofArtin σ r hr).toFun α β = σ α (r β) / r β := rfl

/-- The defining conditions of an `n`-th Hilbert symbol `S` on `F`, exposed as a single
statement: its value is the defining quotient `S.artin α (S.root β) / S.root β`, and its chosen
root satisfies the root law `S.root β ^ n = algebraMap F E β`. -/
theorem spec (S : HilbertSymbol F E n) :
    (∀ α β, S.toFun α β = S.artin α (S.root β) / S.root β) ∧
      ∀ β, S.root β ^ n = algebraMap F E β := ⟨S.toFun_eq, S.root_pow⟩

theorem toFun_pow_eq_one (S : HilbertSymbol F E n) (α β : Fˣ) : S.toFun α β ^ n = 1 := by
  have hβ : algebraMap F E (β : F) ≠ 0 :=
    Units.ne_zero (Units.map (algebraMap F E).toMonoidHom β)
  simp only [S.toFun_eq, div_pow, ← map_pow, S.root_pow, AlgEquiv.commutes, div_self hβ]

end HilbertSymbol
