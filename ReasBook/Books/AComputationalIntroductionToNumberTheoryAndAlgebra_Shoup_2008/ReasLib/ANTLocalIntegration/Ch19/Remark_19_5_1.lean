/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_1_Setup

/-!
# Remark 19.5.1: algorithms for finite fields

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 540.




See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 540.







Clause (1) is the announcement of the chapter's subject matter — discussion prose, with no
mathematical assertion to own. Clause (2) is the standing setup, formalized here through the
`Type`-valued carrier `Ch19.FiniteFieldComputationModel` (explicit data `p`, `w`, `q` and a
random-element generator, with the `Prop`-valued condition `q = p ^ w`). The labeled
source-facing declaration `remark_19_5_1_setup_card` exposes the source's standing condition, and
the canonical finite-field facts behind it are recorded in the trailing labeled `#check` block.
The reusable carrier and its companion API live in the imported foundation module
`Ch19.Remark_19_5_1_Setup`.
-/

public section

open Ch19

namespace Ch19

universe u

variable {p w : ℕ} {F : Type u} [Field F] [Finite F] [CharP F p]

/-- Remark 19.5.1: the standing setup of §20. From the computation model `M` — a finite field `F`
of characteristic `p` supplied with the numbers `p`, `w`, `q` and a random-element generator — the
source's standing condition `q = p ^ w` holds for the model's cardinality `q = M.q`. This is the
setup fixed throughout the chapter's algorithms. -/
theorem remark_19_5_1_setup_card (M : FiniteFieldComputationModel p w F) :
    M.q = p ^ w :=
  sorry

end Ch19

/-
Canonical vocabulary behind Remark 19.5.1: mathlib's finite-field facts giving the source's
standing condition `q = p ^ w` — a finite field of characteristic `p` has prime-power cardinality,
and its cardinality is `p ^ [F : Z_p]`.
-/
#check @FiniteField.card
#check @FiniteField.pow_finrank_eq_natCard
#check @GaloisField.card

end
