/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.RingTheory.Subring.Membership

/-!
# Proposition 7.2.2: an expanded characterization of subrings

Shoup, §7.1.3: a subset `S` of a ring `R` is a subring if and only if `1_R ∈ S` and, for all
`a, b ∈ S`, one has `a + b ∈ S`, `-a ∈ S`, and `ab ∈ S`.

The canonical mathlib owner of "subset of `R` that is a ring under the operations of `R`" is the
bundled type `Subring R`. The reusable statement
`ReasLib.exists_subring_coe_eq_iff` records the source's criterion for an arbitrary subset
`S : Set R` as the equivalent existence of a bundled subring with carrier `S`.
-/

public section

universe u

/- Proposition 7.2.2: A subset `S` of a ring `R` is a subring — i.e. the carrier of some bundled
`Subring R` — if and only if `1_R ∈ S` and, for all `a, b ∈ S`, the elements `a + b`, `-a`, and
`a * b` all lie in `S`. -/
#check (ReasLib.exists_subring_coe_eq_iff :
  ∀ {R : Type u} [Ring R] (S : Set R),
    (∃ T : Subring R, (T : Set R) = S) ↔
      (1 : R) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S ∧ -a ∈ S ∧ a * b ∈ S)

end
