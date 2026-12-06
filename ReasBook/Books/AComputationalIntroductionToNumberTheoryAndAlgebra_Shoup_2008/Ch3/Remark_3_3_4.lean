/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Remark 3.3.4: the limits of the RAM running-time model

The source's remark is a qualitative caveat, not a mathematical assertion. It observes that the
unit-cost RAM running time defined in §3.2 is only a *rough* predictor of performance on an actual
machine, because: on a real machine different instructions may take significantly different amounts
of time (for instance a division instruction may take much longer than an addition instruction);
the cache may significantly affect the time taken to load or store the operands of an instruction;
and the precise running time of an algorithm given by a high-level description depends on the
quality of its translation into "machine code". The source nevertheless adopts RAM running time as
a good "first order" predictor of real-machine performance in many cases, and reports running times
only up to a big-O estimate, so that implementation-specific constant factors are "swept under the
rug".

Nothing here defines a mathematical object or asserts a proposition: the instruction-cost, cache,
and translation-quality caveats are informal opinions the source does not axiomatize, and the only
formal vocabulary the remark invokes is the big-O estimate of running time, whose canonical owner
`Asymptotics.IsBigO` (and its explicit-constant form `Asymptotics.IsBigOWith`) already lives in
mathlib, imported into this chapter through `Ch3.Definition_3_2_1_Eventually`. No other
asymptotics predicate belongs to this remark.

The labeled `#check` block below records that reusable vocabulary; the file deliberately
introduces no declaration.
-/

/- Remark 3.3.4 (check-only entry): the remark asserts no proposition of its own, but names one
formal notion — the big-O estimate of running time under which the source reports its algorithm
costs — whose canonical owner is `Asymptotics.IsBigO`, with explicit-constant form
`Asymptotics.IsBigOWith`. Mathlib's `Asymptotics.IsBigO l f g` is the sense that some constant `c`
bounds `‖f x‖` by `c * ‖g x‖` eventually along `l`, so implementation-specific constant
factors are exactly what it "sweeps under the rug"; the explicit-constant form is
`Asymptotics.IsBigOWith c l f g`, and the "for all sufficiently large inputs" reading is the
filter `l = atTop`. -/
#check (Asymptotics.isBigO_iff_isBigOWith :
  ∀ {α E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F] {l : Filter α}
    {f : α → E} {g : α → F},
    Asymptotics.IsBigO l f g ↔ ∃ c : ℝ, Asymptotics.IsBigOWith c l f g)
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
