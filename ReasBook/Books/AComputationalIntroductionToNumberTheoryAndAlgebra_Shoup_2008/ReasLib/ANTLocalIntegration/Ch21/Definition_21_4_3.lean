/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Countable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_3_FiniteOrInfinite

/-!
# Definition 21.4.3 (book: Appendix A3): countable sets

Source (Shoup, Appendix A3, keyed as Definition 21.4.3): a set `S` is called **countable** if it
is either finite or countably infinite.

Mathlib already owns this notion as the Prop-valued predicate `Set.Countable`. The source's
two-case characterization is recovered from `Set.Finite.countable` (finite sets are countable)
together with Definition 21.4.2's bijection owner `Set.CountablyInfinite`, which is equivalent to
`Set.Countable ∧ Set.Infinite`.
-/

@[expose] public section

namespace Set

/-- Definition 21.4.3: a set `S` is **countable** if it is either finite or countably infinite,
where `CountablyInfinite` is the bijection owner `Nonempty (ℕ+ ≃ s)` of Definition 21.4.2. -/
theorem countable_iff_finite_or_countablyInfinite {s : Set α} :
    s.Countable ↔ s.Finite ∨ s.CountablyInfinite :=
  sorry

end Set

/- Definition 21.4.3: canonical mathlib owners for the source notion.

`Set.Countable` is the owner of "`S` is countable"; `Set.Finite.countable` gives the finite case;
`Set.countable_iff_finite_or_infinite` is the mathlib-facing case split; and
`Set.countable_infinite_iff_nonempty_denumerable` identifies the countably infinite case with a
`Denumerable` enumeration.
-/
#check @Set.Countable
#check @Set.Finite.countable
#check @Set.countable_iff_finite_or_infinite
#check @Set.countable_infinite_iff_nonempty_denumerable
