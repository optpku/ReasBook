/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_124_InducedCharacter
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L] [IsGalois K L]

structure ArtinLFunction where
  /-- The value `𝓛(s, χ, L : L^H)` of the Artin L-function of `L : K` associated with the subgroup
  `H ≤ Gal(L/K)` and the character `χ : H → ℂ`. -/
  toFun : (H : Subgroup Gal(L/K)) → ℂ → (H → ℂ) → ℂ
  /-- The induction property of the Artin L-function: the L-function of the by `χ` induced
  character `χ_*` of `Gal(L/K)`, induced from the subgroup `H`, agrees with the L-function of `χ`
  on the intermediate field `L^H`. -/
  induction_property : ∀ (H : Subgroup Gal(L/K)) (χ : H → ℂ) (s : ℂ),
    toFun ⊤ s (Representation.topCharacter (Representation.inducedCharacter H χ)) = toFun H s χ
  /-- The Artin L-function of the trivial character `1` of the trivial subgroup `{1} ≤ Gal(L/K)`,
  that is to say of the base change `L : L`, is the Dedekind zeta function `ζ_L` of `L`. -/
  trivialCharacter_eq_dedekindZeta : ∀ s : ℂ, toFun ⊥ s (fun _ ↦ 1) = dedekindZeta L s
  /-- The trivial character of the full group has L-function ζ_K. -/
  trivialCharacter_top_eq_dedekindZeta : ∀ s : ℂ, toFun ⊤ s (fun _ ↦ 1) = dedekindZeta K s

namespace ArtinLFunction

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L] [IsGalois K L]

/-- Construction of an Artin L-function theory of `L : K` from its value family and from proofs of
the two defining conditions: the induction property and the base case `𝓛(s, 1, L : L) = ζ_L(s)`. -/
def ofValues (toFun : (H : Subgroup Gal(L/K)) → ℂ → (H → ℂ) → ℂ)
    (induction_property : ∀ (H : Subgroup Gal(L/K)) (χ : H → ℂ) (s : ℂ),
      toFun ⊤ s (Representation.topCharacter (Representation.inducedCharacter H χ)) = toFun H s χ)
    (trivialCharacter_eq_dedekindZeta : ∀ s : ℂ, toFun ⊥ s (fun _ ↦ 1) = dedekindZeta L s)
    (trivialCharacter_top_eq_dedekindZeta : ∀ s : ℂ,
      toFun ⊤ s (fun _ ↦ 1) = dedekindZeta K s) :
    ArtinLFunction K L :=
  ⟨toFun, induction_property, trivialCharacter_eq_dedekindZeta,
    trivialCharacter_top_eq_dedekindZeta⟩

theorem spec (A : ArtinLFunction K L) :
    (∀ (H : Subgroup Gal(L/K)) (χ : H → ℂ) (s : ℂ),
      A.toFun ⊤ s (Representation.topCharacter (Representation.inducedCharacter H χ)) =
        A.toFun H s χ) ∧
      (∀ s : ℂ, A.toFun ⊥ s (fun _ ↦ 1) = dedekindZeta L s) ∧
      ∀ s : ℂ, A.toFun ⊤ s (fun _ ↦ 1) = dedekindZeta K s := by
  cases A
  exact ⟨by assumption, by assumption, by assumption⟩

/-- The Artin L-function of the trivial character over K is ζ_K. -/
theorem toFun_top_trivial (A : ArtinLFunction K L) (s : ℂ) :
    A.toFun ⊤ s (fun _ ↦ 1) = dedekindZeta K s :=
  A.trivialCharacter_top_eq_dedekindZeta s

/-- The base-field instance of the induction property: the Artin L-function of the character
induced by the trivial character `1` of the trivial subgroup `{1} ≤ Gal(L/K)` is the Dedekind zeta
function of `L`, `𝓛(s, 1_*, L : K) = ζ_L(s)`. -/
theorem induction_property_bot (A : ArtinLFunction K L) (s : ℂ) :
    A.toFun ⊤ s (Representation.topCharacter
      (Representation.inducedCharacter (⊥ : Subgroup Gal(L/K)) (fun _ ↦ 1))) =
      dedekindZeta L s :=
  (A.induction_property ⊥ (fun _ ↦ 1) s).trans (A.trivialCharacter_eq_dedekindZeta s)

end ArtinLFunction

end NumberField
