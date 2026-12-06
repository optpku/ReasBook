/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Lattice

public section

universe u

namespace Ch7

/-!
# Remark 7.5.2: the zero ideal, the whole ring, and the unit criterion

Shoup, §7.3 Ideals and quotient rings: the subset `{0_R}` and the whole ring `R` are ideals of `R`,
and an ideal `I` equals `R` exactly when `1_R ∈ I`.

In Lean these are the lattice elements `⊥` and `⊤` of `Ideal R`, and the equivalence is mathlib's
`Ideal.eq_top_iff_one`, whose proof uses precisely the closure of `I` under multiplication by
elements of `R`.
-/

/-
Remark 7.5.2: `{0}` and `R` are ideals of `R`, and an ideal `I` satisfies `I = R ↔ 1_R ∈ I`.
The canonical mathlib API for these clauses, with complete types pinned:
-/

#check (Submodule.bot_coe : ∀ {R : Type u} [Ring R], ((⊥ : Ideal R) : Set R) = ({0} : Set R))
#check (Submodule.top_coe : ∀ {R : Type u} [Ring R], ((⊤ : Ideal R) : Set R) = (Set.univ : Set R))
#check (Ideal.eq_top_iff_one : ∀ {R : Type u} [Ring R] (I : Ideal R), I = ⊤ ↔ (1 : R) ∈ I)

end Ch7

end
