/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn

/-!
# The mutually independent triple `X, Y, Y'`

The reusable independence owner of Exercise 8.6.5 (the book's Exercise 8.38) and of the later
balls-and-bins items. The source assumes that the *family* `X, Y, Y'` is mutually independent,
where `X` takes values in a set `S` and `Y`, `Y'` take values in a set `T`. Since the codomains
differ, mathlib's `ProbabilityTheory.iIndepFun`, which needs a single dependent codomain family,
is not directly writable.

`tripleFamily` packages `X, Y, Y'` as such a family over the three-element index type `TripleIdx`,
and `indepTriple X Y Y' P` is the resulting mutual-independence predicate. Mutual independence is
kept as the canonical `iIndepFun` owner under this thin wrapper, so the companion API can expose
the product-factorization form and the pairwise/`IndepFun` extractions without weakening the
hypothesis to pairwise independence (which is strictly weaker for three variables).

This predicate is the owner used by later Chapter 8 independence items, so it lives in its own
directly importable module.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

universe u

namespace ProbabilityTheory

/-- The three-element index type for the family `X, Y, Y'`: the value `x` carries the random
variable `X : Ω → S` and the values `y`, `y'` the identically-typed random variables
`Y, Y' : Ω → T`. This is internal scaffolding for the `iIndepFun` reading of the heterogeneous
triple and is not part of the source-facing API. -/
inductive TripleIdx : Type
  | x : TripleIdx
  | y : TripleIdx
  | y' : TripleIdx
  deriving DecidableEq, Fintype

/-- The dependent codomain family of the triple: index `x` has codomain `S` and both indices
`y`, `y'` have codomain `T`. Internal scaffolding for `tripleFamily`. -/
def tripleβ (S T : Type u) : TripleIdx → Type u
  | .x => S
  | .y => T
  | .y' => T

/-- The canonical measurable-space structure on the codomain family `tripleβ S T`: `S` at index
`x`, and `T` at the indices `y`, `y'`. This is the instance under which `iIndepFun` reads the
heterogeneous family `X, Y, Y'`; it is a single canonical choice so it is registered globally. -/
instance tripleβ.instMeasurableSpace (S T : Type u) [MeasurableSpace S] [MeasurableSpace T] :
    ∀ i, MeasurableSpace (tripleβ S T i)
  | .x => inferInstanceAs (MeasurableSpace S)
  | .y => inferInstanceAs (MeasurableSpace T)
  | .y' => inferInstanceAs (MeasurableSpace T)

variable {Ω : Type u} [MeasurableSpace Ω] {S T : Type u} [MeasurableSpace S] [MeasurableSpace T]

/-- `tripleFamily X Y Y'` is the index-indexed family of random variables whose `x`-coordinate is
`X`, and whose `y`- and `y'`-coordinates are `Y` and `Y'`. It is the single-codomain-family form
of the source's heterogeneous triple `X, Y, Y'`, used to state mutual independence through
`ProbabilityTheory.iIndepFun`. -/
def tripleFamily (X : Ω → S) (Y Y' : Ω → T) : ∀ i : TripleIdx, Ω → tripleβ S T i
  | .x => X
  | .y => Y
  | .y' => Y'

/-- The family of random variables `X, Y, Y'` is mutually independent with respect to `P` when it
is `iIndepFun`-independent as a single family. Concretely, every finite subfamily indexed by a
`Finset` of coordinates has probability that factors as the product of the individual
probabilities. Recording the *mutual* independence (rather than the three pairwise `IndepFun`
facts, which are strictly weaker) is the exact source hypothesis of Exercise 8.6.5. -/
def indepTriple (X : Ω → S) (Y Y' : Ω → T) (P : Measure Ω) : Prop :=
  iIndepFun (tripleFamily X Y Y') P

/-- Defining/spec form of `indepTriple`: the triple `X, Y, Y'` is mutually independent with
respect to `P` exactly when the packaged family `tripleFamily X Y Y'` satisfies
`ProbabilityTheory.iIndepFun`. -/
theorem indepTriple_iff_iIndepFun (X : Ω → S) (Y Y' : Ω → T) (P : Measure Ω) :
    indepTriple X Y Y' P ↔ iIndepFun (tripleFamily X Y Y') P := Iff.rfl

/-- Product-factorization characterization of `indepTriple`. The triple `X, Y, Y'` is mutually
independent with respect to `P` exactly when, for every finite set of coordinates `J` and every
choice of measurable sets `sets i ⊆ tripleβ i`, the probability of the intersection of the
preimages `tripleFamily X Y Y' i ⁻¹' sets i` over `i ∈ J` equals the product of the individual
probabilities. This is the form used to derive the `α²` bound of Exercise 8.6.5 (1), and it is the
canonical product-form bridge to mathlib's `iIndepFun_iff_measure_inter_preimage_eq_mul`. -/
theorem indepTriple_iff_measure_inter_preimage_eq_mul
    (X : Ω → S) (Y Y' : Ω → T) (P : Measure Ω) :
    indepTriple X Y Y' P ↔
      ∀ (J : Finset TripleIdx) (sets : ∀ i : TripleIdx, Set (tripleβ S T i)),
        (∀ i, i ∈ J → MeasurableSet (sets i)) →
          P (⋂ i ∈ J, tripleFamily X Y Y' i ⁻¹' sets i)
            = ∏ i ∈ J, P (tripleFamily X Y Y' i ⁻¹' sets i) := by
  rw [indepTriple_iff_iIndepFun]
  exact iIndepFun_iff_measure_inter_preimage_eq_mul

/-- Extraction fact: mutual independence of `X, Y, Y'` implies that `Y` and `Y'` are (pairwise)
independent. This is the projection used by Exercise 8.6.5 (2), where the diagonal `Y ≠ Y'` term
is controlled by the independence of the two `T`-valued variables. -/
theorem indepTriple.indepFun_snd {X : Ω → S} {Y Y' : Ω → T} {P : Measure Ω}
    (h : indepTriple X Y Y' P) : IndepFun Y Y' P :=
  h.indepFun (i := .y) (j := .y') (by decide)

/-- Extraction fact: mutual independence of `X, Y, Y'` gives the two-factor independence of `X`
from the joint pair `ω ↦ (Y ω, Y' ω)`, provided all three variables are measurable. This is the
form used to decouple the `S`-valued variable `X` from the `T`-valued pair in Exercise 8.6.5 (1). -/
theorem indepTriple.indepFun_joint {X : Ω → S} {Y Y' : Ω → T} {P : Measure Ω}
    (h : indepTriple X Y Y' P) (hX : Measurable X) (hY : Measurable Y) (hY' : Measurable Y') :
    IndepFun X (fun ω ↦ (Y ω, Y' ω)) P :=
  IndepFun.symm (h.indepFun_prodMk
    (fun i ↦ by
      cases i with
      | x => exact hX
      | y => exact hY
      | y' => exact hY')
    .y .y' .x (by decide) (by decide))

end ProbabilityTheory
