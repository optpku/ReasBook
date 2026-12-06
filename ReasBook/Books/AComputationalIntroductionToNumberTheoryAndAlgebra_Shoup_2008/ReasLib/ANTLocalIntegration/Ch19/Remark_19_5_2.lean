/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_1_Setup

/-!
# Remark 19.5.2: the standing assumption of §20

Source (Shoup, §20 "Algorithms for finite fields"):

> Throughout this chapter, `F` denotes a finite field of characteristic `p` and cardinality
> `q = p ^ w`.

This remark adds no new mathematical object: it restates, as a standing hypothesis of the chapter,
the setup already formalized by `Ch19.FiniteFieldComputationModel` in the imported foundation
module `Ch19.Remark_19_5_1_Setup`. The labeled source-facing declaration
`remark_19_5_2_standing_setup` exposes the source's condition `q = p ^ w` for an arbitrary
computation model `M`, and the trailing labeled `#check` block records the canonical finite-field
vocabulary (mathlib's `FiniteField.card`, `FiniteField.pow_finrank_eq_natCard`, `GaloisField.card`)
behind that sentence. No new carrier, class, structure, or instance is introduced here.

## Translation

* `p`, `w`, `q` remain the explicit natural-number data owned by `FiniteFieldComputationModel`.
* The ambient field hypotheses `Field F`, `Finite F`, `CharP F p` stay typeclass assumptions,
  exactly as in `Ch19/Remark_19_5_1.lean`.
* The model `M` is an explicit parameter; nothing is derived from it by instance search.
-/

public section

open Ch19

namespace Ch19

universe u

variable {p w : ℕ} {F : Type u} [Field F] [Finite F] [CharP F p]

/-- Remark 19.5.2: the standing assumption of §20. For every computation model `M` — a finite
field `F` of characteristic `p` supplied with the numbers `p`, `w`, `q` and a random-element
generator — the model's cardinality satisfies `q = p ^ w`. This is the setup fixed throughout the
chapter's algorithms. -/
theorem remark_19_5_2_standing_setup (M : FiniteFieldComputationModel p w F) :
    M.q = p ^ w :=
  sorry


/-- The parameters refer to the actual characteristic and cardinality of F. -/
theorem standard_parameters_actual (M : FiniteFieldComputationModel p w F) :
    ringChar F = p ∧ Nat.card F = M.q ∧ M.q = p ^ w := sorry

end Ch19

/-
Canonical vocabulary behind Remark 19.5.2: the source's standing condition `q = p ^ w` — a finite
field of characteristic `p` has prime-power cardinality, expressed through the existing carrier and
mathlib's finite-field facts. This block is check-only and carries no declaration.
-/
#check @Ch19.FiniteFieldComputationModel
#check @FiniteField.card
#check @FiniteField.pow_finrank_eq_natCard
#check @GaloisField.card

end
