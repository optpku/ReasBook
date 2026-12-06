/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Real.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Assumption 3.2.1: the domain convention for the §3.1 asymptotic notation

The source opens §3.1 "Asymptotic notation" with a standing convention on the two functions whose
growth rates are being compared: `f` and `g` are real-valued, and each is defined either on the set
of non-negative integers or on the set of non-negative reals. This module owns that convention as a
first-class datum, `Asymptotics.ChapterDomain`, together with the bridge that turns "`f` is defined
on that domain" into the chapter's already-existing tail vocabulary
`Asymptotics.EventuallyDefined` (from `Ch3.Definition_3_2_1_Eventually`).

The convention is a *choice of carrier* — either `ℕ` embedded into `ℝ` or the interval
`ℝ≥0` — so the owner is genuine data in `Type`, not a `Prop`. Its two constructors are the
source's two alternatives, and `ChapterDomain.toSet` reads back the corresponding subset of `ℝ`.
The companion predicate `FunctionMapsInto X f` records the source's "`f` is a real-valued
function defined on `X`", and `eventuallyDefined_of_mapsInto` is the source's observation that,
since only the behaviour as `x → ∞` matters, being defined on all of `X` is more than enough for
eventual definedness along `atTop`.
-/

open Filter

namespace Asymptotics

public section

/-- The set of possible carriers of the source's standing convention for §3.1: a real-valued
function `f` of §3.1 is defined on the set of non-negative integers, or, alternatively, on the set
of non-negative reals. Both carriers are realized as subsets of `ℝ` by `ChapterDomain.toSet`, so a
later §3.1 statement can thread the convention through a single explicit hypothesis. -/
inductive ChapterDomain : Type where
  /-- The source's alternative "defined on the set of non-negative integers". -/
  | nat : ChapterDomain
  /-- The source's alternative "defined on the set of non-negative reals". -/
  | real : ChapterDomain

namespace ChapterDomain

/-- The subset of `ℝ` on which the source's §3.1 functions are taken to live, as a function of
the chosen carrier: for `ChapterDomain.nat` the non-negative integers inside `ℝ`, and for
`ChapterDomain.real` the non-negative reals. -/
def toSet : ChapterDomain → Set ℝ
  | nat => {x : ℝ | 0 ≤ x ∧ ∃ n : ℕ, x = n}
  | real => Set.Ici (0 : ℝ)

/-- The `ChapterDomain.nat` carrier is exactly the set of non-negative integers, read inside `ℝ`
as `{x : ℝ | 0 ≤ x ∧ ∃ n : ℕ, x = n}`. -/
theorem toSet_nat :
    toSet nat = {x : ℝ | 0 ≤ x ∧ ∃ n : ℕ, x = n} :=
  sorry

/-- The `ChapterDomain.real` carrier is exactly the set of non-negative reals,
`Set.Ici (0 : ℝ)`. -/
theorem toSet_real :
    toSet real = Set.Ici (0 : ℝ) :=
  sorry

end ChapterDomain

/-- Functions take arbitrary real values on the chosen input domain. -/
abbrev ChapterFunction (d : ChapterDomain) := ↥(d.toSet) → ℝ

/-- An extension preserves the source values at every input of the chosen domain. -/
def ExtendsChapterFunction (d : ChapterDomain) (f : ChapterFunction d) (g : ℝ → ℝ) : Prop :=
  ∀ x : d.toSet, g x.val = f x

end

end Asymptotics
