/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter

/-!
# Notation 3.2.2: anonymous-function notation for the asymptotic relations

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 69.




The anonymous function is kept explicit by the user of the binary relation: writing `f = O(g)` in a
computation means introducing an ordinary function `f : α → ℝ` satisfying the corresponding relation
to `g`, with the chapter's standing assumptions (`EventuallyDefined` for `f` and `g`,
`EventuallyPositive` for `g`). The relation owners are the existing `Asymptotics.IsBigO`,
`Asymptotics.IsBigOmega`, `Asymptotics.IsThetaWithin`, and `Asymptotics.IsLittleO` from
`Ch3/Definition_3_2_2.lean`; no new relation owner or notation layer is introduced, and the notation
is not asserted to produce an anonymous function.

The specialized readings are companion theorems using the real-valued constant-one function
`fun _ ↦ (1 : ℝ)`: `isBigO_one` is the `O(1)` reading (bounded in absolute value by a constant) and
`isLittleO_one` is the `o(1)` reading (tending to zero), for a general filter `l`.
-/

open Filter Asymptotics

public section

section

variable {α : Type u}

/-- Notation 3.2.2 (1) (`O(1)`): a function is denoted by `O(1)` along `l`, meaning `f =O[l] 1`,
if and only if `‖f‖` is eventually bounded by a constant. -/
theorem isBigO_one (l : Filter α) (f : α → ℝ) :
    f =O[l] (fun _ : α ↦ (1 : ℝ)) ↔ IsBoundedUnder (· ≤ ·) l fun x ↦ ‖f x‖ :=
  sorry

/-- Notation 3.2.2 (2) (`o(1)`): a function is denoted by `o(1)` along `l`, meaning `f =o[l] 1`,
if and only if `f` tends to `0` along `l`. -/
theorem isLittleO_one (l : Filter α) (f : α → ℝ) :
    f =o[l] (fun _ : α ↦ (1 : ℝ)) ↔ Tendsto f l (nhds 0) :=
  sorry

end

end

/- General relation owners: `O(g)`, `Ω(g)`, `Θ(g)`, `o(g)` denote anonymous functions satisfying the
corresponding existing asymptotic relation to `g`. -/
#check IsBigO
#check IsBigOmega
#check IsThetaWithin
#check IsLittleO

/- Canonical one-symbol lemmas and the specialized readings `O(1)` (bounded in absolute value
by a constant) and `o(1)` (tending to zero) on real-valued functions. -/
#check isBigO_one
#check isLittleO_one
#check isBigO_one_iff
#check isLittleO_one_iff
