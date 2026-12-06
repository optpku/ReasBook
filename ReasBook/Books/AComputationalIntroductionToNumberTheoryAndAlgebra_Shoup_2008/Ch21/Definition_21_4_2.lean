/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.PNat.Equiv

/-!
# Definition 21.4.2 (book: Appendix A3): countably infinite sets

Source (Shoup, Appendix A3, keyed as Definition 21.4.2): with `Z+ := {1, 2, 3, …}` the set of
positive integers, a set `S` is called **countably infinite** if there is a bijection
`f : Z+ → S`; in this case the elements of `S` can be enumerated as `x₁, x₂, x₃, …`, where
`xᵢ := f i`.

Mathlib has no named owner for this notion: it is decomposed as `Set.Countable s` (an injective
map `s → ℕ`) together with `Set.Infinite s` (`¬ s.Finite`). This file introduces the source-named
predicate `Set.CountablyInfinite` whose defining datum is exactly the source bijection, taking
`Z+` to be `ℕ+` (with `Equiv.pnatEquivNat : ℕ+ ≃ ℕ`), and bridges it to the canonical
`Set.Countable ∧ Set.Infinite` decomposition.
-/

@[expose] public section

open Set

namespace Set

/-- Definition 21.4.2: with `Z+ := {1, 2, 3, …}` (taken here as `ℕ+`), a set `S` is **countably
infinite** when there is a bijection `f : Z+ → S`; the defining datum is `Nonempty (ℕ+ ≃ s)`. -/
protected def CountablyInfinite (s : Set α) : Prop :=
  Nonempty (ℕ+ ≃ s)

/-- Definitional characterization: `s.CountablyInfinite` holds exactly when there is an
equivalence `ℕ+ ≃ s`. -/
theorem countablyInfinite_iff_nonempty_equiv {s : Set α} :
    s.CountablyInfinite ↔ Nonempty (ℕ+ ≃ s) :=
  sorry

/-- `s` is countably infinite if and only if `s` is countable and infinite, i.e.
`Set.Countable s ∧ Set.Infinite s`. -/
theorem countablyInfinite_iff {s : Set α} : s.CountablyInfinite ↔ s.Countable ∧ s.Infinite :=
  sorry

/-- `s` is countably infinite if and only if `s` admits a bijection from `ℕ`, so that `S` can be
enumerated as `x₁, x₂, x₃, …`. -/
theorem countablyInfinite_iff_exists_equiv_nat {s : Set α} :
    s.CountablyInfinite ↔ Nonempty (ℕ ≃ s) :=
  sorry

/-- The source's literal bijection form: `s` is countably infinite exactly when there is a
bijection `f : ℕ+ → s`, i.e. `f : Z+ → S`, with `xᵢ := f i`. -/
theorem exists_bijection {s : Set α} :
    s.CountablyInfinite ↔ ∃ f : ℕ+ → s, Function.Bijective f :=
  sorry

/-- A countably infinite set is countable, in the canonical `Set.Countable` sense. -/
theorem countable_of_countablyInfinite {s : Set α} (h : s.CountablyInfinite) :
    s.Countable :=
  sorry

/-- The chosen enumeration bijection `ℕ+ ≃ s` of a countably infinite set, used to enumerate
`S` as `x₁, x₂, x₃, …` with `xᵢ := f i`. -/
noncomputable def equivOfCountablyInfinite (s : Set α) (h : s.CountablyInfinite) : ℕ+ ≃ s :=
  Classical.choice h

/-- The chosen enumeration bijection `equivOfCountablyInfinite s h` is bijective, i.e. it is a
bijection `Z+ → S` in the sense of the source. -/
theorem bijection_spec (s : Set α) (h : s.CountablyInfinite) :
    Function.Bijective (equivOfCountablyInfinite s h : ℕ+ → s) :=
  sorry

end Set
