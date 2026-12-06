/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_3_Splitting
public import Mathlib.Logic.Relation

/-!
# Staged splitting loop of the equal-degree factorization algorithm

Source-exact stage semantics for `Ch20/Proposition_20_5_3.lean` (source Proposition 20.5.3, the
"basic splitting strategy" of §20.4.2, Shoup, *A Computational Introduction to Number Theory and
Algebra*).

The state owner `EdFComplexity.PartialFactorization R f` and the general refinement relation
`EdFComplexity.PartialFactorization.Refines`, the termination surface `IsComplete r`, and the
initial state `initial` live in `Ch20.Proposition_20_5_3_Splitting`. This module owns the pieces
specific to the staged loop of the source's "the algorithm proceeds in stages ... we continue in
this way until `|H| = r`":

* `PartialFactorization.Splits`: the source-exact one-stage replacement, which additionally
  requires the two replacement factors to be monic;
* `PartialFactorization.Step`: the stage recurrence;
* `PartialFactorization.card_lt_of_step`: strict growth of `|H|` across a stage;
* `PartialFactorization.SplitRun`: the states reachable from the initial `H = {f}` by finitely many
  stages, together with its induction principle `SplitRun.induction`;
* the run invariants `splitRun_prod`, `splitRun_monic`, `splitRun_nonconstant`.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {R : Type u} [CommRing R] {f : R[X]}

/-- The source's exact one-stage replacement: `Q` is obtained from `P` by replacing a current
monic non-constant factor `h ∈ P.carrier` with two distinct, fresh, monic, non-constant, non-unit
factors `h₁`, `h₂` satisfying `h = h₁ * h₂`, i.e.
`Q.carrier = P.carrier.erase h ∪ {h₁, h₂}`.
This is the source's substitution `H ↦ H \ {h} ∪ {h₁, h₂}` in the §20.4.2 splitting
strategy. It refines `PartialFactorization.Refines` by the monicity of `h₁` and `h₂`. -/
def PartialFactorization.Splits [DecidableEq R[X]] (P Q : PartialFactorization R f) : Prop :=
  ∃ h h₁ h₂ : R[X], h ∈ P.carrier ∧ h.Monic ∧ h.natDegree ≠ 0 ∧
    Q.carrier = (P.carrier.erase h) ∪ {h₁, h₂} ∧ h = h₁ * h₂ ∧
    h₁.Monic ∧ h₂.Monic ∧ h₁.natDegree ≠ 0 ∧ h₂.natDegree ≠ 0 ∧
    h₁ ≠ h₂ ∧ h₁ ∉ P.carrier.erase h ∧ h₂ ∉ P.carrier.erase h ∧
    ¬ IsUnit h₁ ∧ ¬ IsUnit h₂

/-- Characterization companion for the source-exact stage relation: unfolding `P.Splits Q` exposes
the parent factor `h`, its monicity and non-constancy, the exact carrier update, the product
equation `h = h₁ * h₂`, and the monic, non-constant, distinct, fresh, non-unit conditions on the
replacement factors `h₁`, `h₂`. -/
theorem PartialFactorization.splits_iff [DecidableEq R[X]] (P Q : PartialFactorization R f) :
    P.Splits Q ↔ ∃ h h₁ h₂ : R[X], h ∈ P.carrier ∧ h.Monic ∧ h.natDegree ≠ 0 ∧
      Q.carrier = (P.carrier.erase h) ∪ {h₁, h₂} ∧ h = h₁ * h₂ ∧
      h₁.Monic ∧ h₂.Monic ∧ h₁.natDegree ≠ 0 ∧ h₂.natDegree ≠ 0 ∧
      h₁ ≠ h₂ ∧ h₁ ∉ P.carrier.erase h ∧ h₂ ∉ P.carrier.erase h ∧
      ¬ IsUnit h₁ ∧ ¬ IsUnit h₂ :=
  sorry

/-- One-way bridge from the source-exact split to the foundation's refinement relation: a `Splits`
stage drops only the monicity of `h₁`, `h₂`, so it is in particular a `Refines` step. The
converse is not asserted, since `Refines` omits the monicity of the replacement factors. -/
theorem PartialFactorization.splits_refines [DecidableEq R[X]] (P Q : PartialFactorization R f)
    (h : P.Splits Q) : P.Refines Q :=
  sorry

/-- Invariant preservation under a source-exact stage: after a split the partial factorization
identity `∏_{g ∈ Q.carrier} g = f` still holds. -/
theorem PartialFactorization.splits_prod [DecidableEq R[X]] (P Q : PartialFactorization R f)
    (h : P.Splits Q) : Q.carrier.prod (fun g ↦ g) = f :=
  sorry

/-- Step relation for the staged equal-degree factorization algorithm: one source-exact `Splits`
stage taking the parent state `P` to its successor `Q`. This is the recurrence of the source's
"with each stage ... we replace `h` by these two factors", state-indexed by the current factor
set. -/
def PartialFactorization.Step [DecidableEq R[X]] (P Q : PartialFactorization R f) : Prop :=
  P.Splits Q

/-- Companion for the step relation: `P.Step Q` holds exactly when `Q` is obtained from `P` by one
source-exact split, i.e. exactly when `P.Splits Q`. -/
theorem PartialFactorization.step_iff [DecidableEq R[X]] (P Q : PartialFactorization R f) :
    P.Step Q ↔ P.Splits Q :=
  sorry

/-- Every split stage strictly increases the number of tracked factors: the parent factor `h` is
removed and two distinct fresh factors are added, so the carrier cardinality grows by one. -/
theorem PartialFactorization.card_lt_of_step [DecidableEq R[X]] (P Q : PartialFactorization R f)
    (hPQ : P.Step Q) : P.carrier.card < Q.carrier.card :=
  sorry

/-- No state splits into itself: the strict growth of the carrier across a stage rules out a
`P.Step P` self-loop. -/
theorem PartialFactorization.not_step_self [DecidableEq R[X]] (P : PartialFactorization R f) :
    ¬ P.Step P :=
  sorry

/-- The staged run of the equal-degree factorization algorithm from the initial state `H = {f}`:
`SplitRun hf hd P` holds when `P` is reached from `PartialFactorization.initial hf hd` by finitely
many source-exact splitting stages `PartialFactorization.Step`. This is the tracked loop surface
for the source's "we continue in this way" iteration. -/
def PartialFactorization.SplitRun [DecidableEq R[X]] (hf : f.Monic) (hd : f.natDegree ≠ 0)
    (P : PartialFactorization R f) : Prop :=
  Relation.ReflTransGen (fun P Q ↦ PartialFactorization.Step P Q)
    (PartialFactorization.initial hf hd) P

/-- The base case of the staged loop: the initial state `H = {f}` is reached by the empty run of
splitting stages, i.e. `SplitRun hf hd (PartialFactorization.initial hf hd)` holds. -/
theorem PartialFactorization.splitRun_initial [DecidableEq R[X]] (hf : f.Monic)
    (hd : f.natDegree ≠ 0) :
    PartialFactorization.SplitRun hf hd (PartialFactorization.initial hf hd) :=
  sorry

/-- `SplitRun.induction` is the induction principle for the staged loop from the initial state
`H = {f}`. For any invariant `motive` holding at the initial state and preserved by every
source-exact splitting stage, `motive` holds at every state reachable by a run of
`PartialFactorization.SplitRun`. This is the recursion surface for the source's "we continue in
this way" iteration. -/
theorem SplitRun.induction [DecidableEq R[X]] (hf : f.Monic) (hd : f.natDegree ≠ 0)
    (motive : PartialFactorization R f → Prop) {Q : PartialFactorization R f}
    (hzero : motive (PartialFactorization.initial hf hd))
    (hstep : ∀ P Q : PartialFactorization R f, motive P →
      PartialFactorization.Step P Q → motive Q) :
    PartialFactorization.SplitRun hf hd Q → motive Q :=
  sorry

/-- `PartialFactorization.splitRun_prod`: the partial factorization identity is preserved by the
staged loop: every state reached from the initial state `H = {f}` by finitely many source-exact
splitting stages still satisfies `∏_{g ∈ P.carrier} g = f`, so the source's "at any stage we
have a partial factorization `f = ∏_{h ∈ H} h`" holds along the "we continue in this way"
iteration. -/
theorem PartialFactorization.splitRun_prod [DecidableEq R[X]] (hf : f.Monic)
    (hd : f.natDegree ≠ 0) (P : PartialFactorization R f)
    (hP : PartialFactorization.SplitRun hf hd P) : P.carrier.prod (fun g ↦ g) = f :=
  sorry

/-- `PartialFactorization.splitRun_monic`: monicity of the tracked factors is preserved by the
staged loop: every state reached from the initial state `H = {f}` by finitely many source-exact
splitting stages has all of its members monic, the source's "`H` is a set of ... monic
polynomials" along the run. -/
theorem PartialFactorization.splitRun_monic [DecidableEq R[X]] (hf : f.Monic)
    (hd : f.natDegree ≠ 0) (P : PartialFactorization R f)
    (hP : PartialFactorization.SplitRun hf hd P) : ∀ g ∈ P.carrier, g.Monic :=
  sorry

/-- `PartialFactorization.splitRun_nonconstant`: non-constancy of the tracked factors is preserved
by the staged loop: every state reached from the initial state `H = {f}` by finitely many
source-exact splitting stages has all of its members non-constant, the source's "`H` is a set of
non-constant ... polynomials" along the run. -/
theorem PartialFactorization.splitRun_nonconstant [DecidableEq R[X]] (hf : f.Monic)
    (hd : f.natDegree ≠ 0) (P : PartialFactorization R f)
    (hP : PartialFactorization.SplitRun hf hd P) : ∀ g ∈ P.carrier, g.natDegree ≠ 0 :=
  sorry

end EdFComplexity
