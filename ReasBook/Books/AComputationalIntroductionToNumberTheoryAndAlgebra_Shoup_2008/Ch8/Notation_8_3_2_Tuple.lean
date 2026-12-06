/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Function.Defs

/-!
# Tuple of random variables

For a family `X : (i : ι) → Ω → S i` of random variables (plain functions, as in
Definition 8.3.1), `rvFamily X : Ω → ((i : ι) → S i)` is the tuple random variable
`ω ↦ (X i ω) i`. This is the reusable owner behind Notation 8.3.2; the source's
`n`-tuple `(X 1, …, X n) : S 1 × ⋯ × S n` is the case `ι = Fin n` with the dependent
product carried by the function space `(i : ι) → S i`; the binary case `ι = Fin 2` is
additionally readable through the product-valued `pairFamily X Y : Ω → S × T`.
-/

@[expose] public section

namespace ProbabilityTheory

universe uΩ uι v

/-- `rvFamily X` is the tuple random variable `ω ↦ (X i ω) i` formed from a family
`X : (i : ι) → Ω → S i` of random variables. -/
def rvFamily {Ω : Type uΩ} {ι : Type uι} {S : ι → Type v}
    (X : (i : ι) → Ω → S i) : Ω → ((i : ι) → S i) :=
  fun ω i ↦ X i ω

/-- The value of the tuple random variable: `rvFamily X ω i = X i ω`. -/
@[simp]
theorem rvFamily_apply {Ω : Type uΩ} {ι : Type uι} {S : ι → Type v}
    (X : (i : ι) → Ω → S i) (ω : Ω) (i : ι) : rvFamily X ω i = X i ω := sorry

/-- The binary product random variable `ω ↦ (X ω, Y ω) : S × T`, the `n = 2` case of
`rvFamily` read in the standard product `S × T` rather than a dependent index family. -/
def pairFamily {Ω : Type uΩ} {S T : Type v} (X : Ω → S) (Y : Ω → T) : Ω → S × T :=
  fun ω ↦ (X ω, Y ω)

/-- The first coordinate of the pair random variable: `(pairFamily X Y ω).fst = X ω`. -/
theorem pairFamily_fst {Ω : Type uΩ} {S T : Type v} (X : Ω → S) (Y : Ω → T) (ω : Ω) :
    (pairFamily X Y ω).fst = X ω := sorry

/-- The second coordinate of the pair random variable: `(pairFamily X Y ω).snd = Y ω`. -/
theorem pairFamily_snd {Ω : Type uΩ} {S T : Type v} (X : Ω → S) (Y : Ω → T) (ω : Ω) :
    (pairFamily X Y ω).snd = Y ω := sorry

end ProbabilityTheory
