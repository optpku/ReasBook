/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_3_Splitting
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The state transition of Algorithm EDF

Reusable foundation for `Ch20/Remark_20_5_5.lean` (source Remark 20.5.5, §20.4.2 "Equal degree
factorization", Shoup, *A Computational Introduction to Number Theory and Algebra*).

Algorithm EDF runs on a monic `f ∈ F[X]` of degree `ℓ > 0` that is the product of
`r := ℓ / k` distinct monic irreducibles, each of degree `k`. It starts from `H = {f}` and, while
`|H| < r`, replaces every `h ∈ H` by `{h}` when `d := gcd (rep (Mₖ (α)), h)` is `1` or `h`, and
otherwise by `{d, h/d}`, where `α` is sampled in `F[X]/(h)` and `rep` takes the monic
representative
of a residue class.

This module owns the executable state of the algorithm as data:

* `EdFComplexity.EDFInput` bundles the source's input and standing hypotheses (monicity, degree
  `ℓ > 0`, `k > 0`, `k ∣ ℓ`, and the distinct monic irreducible degree-`k` factor condition).
  The source's `r` is the derived datum `ℓ / k`.
* `EdFComplexity.SampledClass` is a sampled quotient class `α ∈ F[X]/(h)` together with the value
  `Mₖ (α)` and its monic representative `rep (Mₖ (α))`.
* `EdFComplexity.EDF` bundles a complete finite run from `{f}` until the stopping threshold
  `|H| = r`, with an explicit sampler and one sample index per while-iteration.
* `EdFComplexity.nextFactors` (with `EDF.next` and its companion `EDF.next_eq`) is one whole
  while-iteration: the union of the per-`h` splits, i.e. the source's `H'`, followed by `H ← H'`.
* `EdFComplexity.gcdPolynomial` and `EdFComplexity.splitFactor` are the source's `d` and the
  `if d = 1 or d = h` case split; `monicScalarMultiple` documents the monic-gcd convention.

The polynomial `Mₖ` enters through the sampled values `Mₖ (α)` (the concrete polynomial is
owned by `Ch20.Remark_20_5_4_AbsTrace` for `p = 2` and by
`Ch20.Definition_20_5_8_Splitting` for `p > 2`).
-/

open Polynomial

@[expose] public section

universe u

namespace EdFComplexity

/-- The input of Algorithm EDF (§20.4.2): a monic `f ∈ F[X]` of degree `ℓ > 0`, a positive `k`,
and an explicit finite factor set `factorSet` whose product is `f` and whose members are distinct
monic irreducible polynomials of common degree `k`. The factor count `r := ℓ / k` is derived data
(`EDFInput.r`). -/
structure EDFInput (F : Type u) [CommRing F] (f : F[X]) (ℓ k : ℕ) where
  /-- The source's distinct factors `f₁, …, f_r` of `f`. -/
  factorSet : Finset F[X]
  /-- The source's hypothesis that `f` is monic. -/
  monic : f.Monic
  /-- The source's hypothesis `deg f = ℓ`. -/
  natDegree_eq : f.natDegree = ℓ
  /-- The source's hypothesis `ℓ > 0`. -/
  pos_degree : 0 < ℓ
  /-- The source's hypothesis that `k` is a positive integer. -/
  pos_k : 0 < k
  /-- The source's hypothesis that `r := ℓ / k` is an integer, i.e. `k ∣ ℓ`. -/
  dvd : k ∣ ℓ
  /-- The source's hypothesis that `f` is the product of the explicit factor set. -/
  factors_eq_prod : ∏ g ∈ factorSet, g = f
  /-- The factor set has `r := ℓ / k` members. -/
  factors_card : factorSet.card = ℓ / k
  /-- Every factor is monic, irreducible, and of degree `k`. -/
  factor_spec : ∀ g ∈ factorSet, g.Monic ∧ Irreducible g ∧ g.natDegree = k

section

variable {F : Type u} [CommRing F] {f : F[X]} {ℓ k : ℕ}

/-- The source's standing condition `f = ∏_{g ∈ factorSet} g`: the input polynomial is the product
of its `r := ℓ / k` distinct monic irreducible factors of degree `k`. -/
theorem EDFInput.factorSet_prod (E : EDFInput F f ℓ k) : ∏ g ∈ E.factorSet, g = f :=
  E.factors_eq_prod

/-- The factor set has `r := ℓ / k` distinct members, as the source requires. -/
theorem EDFInput.factorSet_card (E : EDFInput F f ℓ k) : E.factorSet.card = ℓ / k :=
  E.factors_card

end

variable {F : Type u} [Field F] {f : F[X]} {ℓ k : ℕ} [DecidableEq F[X]]

/-- Every member of `factorSet` is monic. -/
theorem EDFInput.factors_monic (E : EDFInput F f ℓ k) {g : F[X]} (hg : g ∈ E.factorSet) :
    g.Monic :=
  (E.factor_spec g hg).1

/-- Every member of `factorSet` is irreducible. -/
theorem EDFInput.factors_irreducible (E : EDFInput F f ℓ k) {g : F[X]} (hg : g ∈ E.factorSet) :
    Irreducible g :=
  (E.factor_spec g hg).2.1

/-- Every member of `factorSet` has degree `k`. -/
theorem EDFInput.factors_natDegree (E : EDFInput F f ℓ k) {g : F[X]} (hg : g ∈ E.factorSet) :
    g.natDegree = k :=
  (E.factor_spec g hg).2.2

variable {F : Type u} [Field F] {f : F[X]} {ℓ k : ℕ} [DecidableEq F[X]]

/-- The source's `r := ℓ / k`, the number of equal-degree factors, read off an EDF input. -/
def EDFInput.r (_ : EDFInput F f ℓ k) : ℕ := ℓ / k

section

variable {h : F[X]}

/-- The canonical quotient class of a representative `r ∈ F[X]` modulo `h`: the residue class of
`r`. -/
noncomputable def residueClass (h r : F[X]) : F[X] ⧸ Ideal.span {h} :=
  Ideal.Quotient.mk (Ideal.span {h}) r

/-- A sampled quotient class of Algorithm EDF: the sampled class `α ∈ F[X]/(h)`, the value of
`Mₖ` at `α` inside the quotient, and its monic canonical representative in `F[X]`. -/
structure SampledClass (h : F[X]) where
  /-- The sampled class `α ∈ F[X]/(h)`. -/
  cls : F[X] ⧸ Ideal.span {h}
  /-- The value `Mₖ (α) ∈ F[X]/(h)`. -/
  val : F[X] ⧸ Ideal.span {h}
  /-- The monic canonical representative `rep (Mₖ (α)) ∈ F[X]`. -/
  rep : F[X]
  /-- The representative is monic. -/
  rep_monic : rep.Monic
  /-- The representative has degree below `h.natDegree`. -/
  rep_natDegree_lt : rep.natDegree < h.natDegree
  /-- The representative lies in the class of the value. -/
  rep_spec : residueClass h rep = val

/-- Constructor for a sampled class from a quotient value and its monic remainder modulo the
monic modulus `h`. This is the source's `rep`: the canonical remainder is monic and has degree
below `h.natDegree`, and it represents the same residue class as the value. -/
noncomputable def SampledClass.ofRep (h : F[X]) (hh : h.Monic)
    (val : F[X] ⧸ Ideal.span {h}) : SampledClass h where
  cls := val
  val := val
  rep := Polynomial.modByMonic val.out h
  rep_monic := sorry
  rep_natDegree_lt := sorry
  rep_spec := sorry

end

/-- The monic normalization of the gcd: `monicScalarMultiple a` is `c • a` with `c` making it
monic
(it is `a` itself when `a = 0`, the documented convention for the zero gcd). -/
noncomputable def monicScalarMultiple (a : F[X]) : F[X] :=
  if a = 0 then 0 else Polynomial.C a.leadingCoeff⁻¹ * a

/-- The gcd of the source's algorithmic step, `d := gcd (rep (Mₖ (α)), h)`, in normalized monic
form `monicScalarMultiple (EuclideanDomain.gcd rep h)`. -/
noncomputable def gcdPolynomial (rep h : F[X]) : F[X] :=
  monicScalarMultiple (EuclideanDomain.gcd rep h)

/-- The monic gcd is a unit multiple of the Euclidean gcd of the representative and `h`. -/
theorem gcdPolynomial_associate (rep h : F[X]) :
    Associated (gcdPolynomial rep h) (EuclideanDomain.gcd rep h) :=
  sorry

/-- The source's case split for one `h`: `{h}` when `d = 1` or `d = h`, and the two-element split
`{d, h / d}` otherwise, where `d := gcdPolynomial rep h`. -/
noncomputable def splitFactor (rep h : F[X]) : Finset F[X] :=
  if gcdPolynomial rep h = 1 ∨ gcdPolynomial rep h = h then {h}
  else {gcdPolynomial rep h, h / gcdPolynomial rep h}

/-- The whole-filter update `H' := ⋃_{h ∈ H} splitFactor (rep (Mₖ (α_h))) h`: the source's
replacement of every `h ∈ H` simultaneously (`H' ← ∅`, then `H' ← H' ∪ …` for each `h`).
-/
noncomputable def stageUpdate (H : Finset F[X]) (rep : (h : F[X]) → h ∈ H → F[X]) :
    Finset F[X] :=
  H.attach.biUnion fun h => splitFactor (rep h.1 h.2) h.1

/-- The sampler of Algorithm EDF: for every current factor set `H` and random sample index `κ`,
the sampled class `α ∈ F[X]/(h)` with the value `Mₖ (α)` and its monic representative
`rep (Mₖ (α))`, for every `h ∈ H`. -/
structure Sampler (F : Type u) [Field F] where
  /-- The type of random sample indices. -/
  Ω : Type u
  /-- The sampled class `α` and the value `Mₖ (α)` for every `h` of the current state. -/
  sample : (H : Finset F[X]) → Ω → (h : F[X]) → h ∈ H → SampledClass h

variable {Ω : Type u}

/-- The whole-set move of one while-iteration of Algorithm EDF from the current factor set `H`,
using the sample index `κ`: `H' ← ∅`, then `H' ← H' ∪ splitFactor (rep (Mₖ (α_h))) h` for
each `h ∈ H`, and finally `H ← H'`. -/
noncomputable def nextFactors (sample : (H : Finset F[X]) → Ω → (h : F[X]) → h ∈ H →
    SampledClass h) (H : Finset F[X]) (κ : Ω) : Finset F[X] :=
  stageUpdate H fun h hh => (sample H κ h hh).rep

/-- The whole-`H` while-iteration is the union of the single-factor splits: the source's
`H' ← ∅`, then `H' ← H' ∪ (split of h)` for each `h ∈ H`. -/
theorem nextFactors_eq_biUnion
    (sample : (H : Finset F[X]) → Ω → (h : F[X]) → h ∈ H → SampledClass h)
    (H : Finset F[X]) (κ : Ω) :
    nextFactors sample H κ =
      H.attach.biUnion (fun h => splitFactor (sample H κ h.1 h.2).rep h.1) :=
  sorry

/-- The `d = 1` or `d = h` case of the source's split: the single factor `{h}` is kept. -/
theorem splitFactor_keep (rep h : F[X])
    (hd : gcdPolynomial rep h = 1 ∨ gcdPolynomial rep h = h) :
    splitFactor rep h = {h} :=
  sorry

/-- The split case of the source: when `d := gcd (rep (Mₖ (α)), h)` is neither `1` nor `h`, the
single factor `h` is replaced by `{d, h/d}`. -/
theorem splitFactor_split (rep h : F[X])
    (hd : gcdPolynomial rep h ≠ 1 ∧ gcdPolynomial rep h ≠ h) :
    splitFactor rep h = {gcdPolynomial rep h, h / gcdPolynomial rep h} :=
  sorry

/-- The source's initial assignment `H ← {f}`: the initial factor set is the singleton `{f}`. -/
noncomputable def initialCarrier (f : F[X]) : Finset F[X] := {f}

omit [DecidableEq F[X]] in
/-- Specification of the initial set: `f` is the unique member of `H = {f}`. -/
theorem initialCarrier_card (f : F[X]) : (initialCarrier f).card = 1 :=
  Finset.card_singleton f

omit [DecidableEq F[X]] in
/-- Specification companion: the initial factor set is literally the singleton `{f}`. -/
theorem initialCarrier_eq_singleton (f : F[X]) : initialCarrier f = {f} :=
  rfl

/-- The source's stopping condition `|H| = r` for the while-loop `while |H| < r`. -/
def Stopped (H : Finset F[X]) (r : ℕ) : Prop := H.card = r

omit [DecidableEq F[X]] in
/-- Specification companion for the stopping condition: `Stopped H r` is the source's `|H| = r`. -/
theorem Stopped_iff (H : Finset F[X]) (r : ℕ) : Stopped H r ↔ H.card = r :=
  Iff.rfl

/-- A finite run of Algorithm EDF (source Remark 20.5.5): the input `f, k` with its standing
hypotheses, an explicit sampler, the sample index of each of the while-iterations, and the
successive factor sets `H`, starting at `{f}`, updated by one whole-set move per iteration, and
ending at the stopping threshold `|H| = r` with `r := ℓ / k`. The randomness of
"choose `α` at random" is represented by the explicit finite sample sequence, not by a probability
space. -/
structure EDF (F : Type u) [Field F] [DecidableEq F[X]] (f : F[X]) (ℓ k : ℕ) where
  /-- The source's input `f, k` and its standing hypotheses. -/
  input : EDFInput F f ℓ k
  /-- The type of random sample indices. -/
  Ω : Type u
  /-- The sampled classes of every factor at every state and sample index. -/
  sample : (H : Finset F[X]) → Ω → (h : F[X]) → h ∈ H → SampledClass h
  /-- The number of while-iterations performed. -/
  iterations : ℕ
  /-- The sample index of each while-iteration. -/
  samples : Fin iterations → Ω
  /-- The current factor set `H` after each number of iterations. -/
  state : Fin (iterations + 1) → Finset F[X]
  /-- The initial assignment `H ← {f}`. -/
  initial_eq : state 0 = initialCarrier f
  /-- One while-iteration: `H ← H'` with `H'` the union of the per-`h` splits. -/
  step_eq : ∀ n : Fin iterations,
    state n.succ = nextFactors sample (state n.castSucc) (samples n)
  /-- The loop exits at the source's threshold `|H| = r`, `r := ℓ / k`. -/
  stop_eq : Stopped (state (Fin.last iterations)) (ℓ / k)

/-- The single whole-set move of an EDF run from a factor set `H` at a sample index `κ`. -/
noncomputable def EDF.next (E : EDF F f ℓ k) (H : Finset F[X]) (κ : E.Ω) :
    Finset F[X] :=
  nextFactors E.sample H κ

/-- Specification companion: `EDF.next` is the union of the per-`h` splits over `h ∈ H`. -/
theorem EDF.next_eq (E : EDF F f ℓ k) (H : Finset F[X]) (κ : E.Ω) :
    E.next H κ =
      H.attach.biUnion (fun h => splitFactor (E.sample H κ h.1 h.2).rep h.1) :=
  sorry

/-- The source's `output H`: the factor set after the last while-iteration. -/
def EDF.output (E : EDF F f ℓ k) : Finset F[X] := E.state (Fin.last E.iterations)

/-- Specification companion: `EDF.output` is the final factor set of the run. -/
theorem EDF.output_eq (E : EDF F f ℓ k) : E.output = E.state (Fin.last E.iterations) :=
  rfl

/-- The source's `r := ℓ / k` for the run's input. -/
def EDF.r (E : EDF F f ℓ k) : ℕ := E.input.r

/-- Specification companion: `EDF.r` is the source's `r := ℓ / k`. -/
theorem EDF.r_eq (E : EDF F f ℓ k) : E.r = ℓ / k :=
  rfl

/-- The stopping threshold of a run: the output has `|H| = r` with `r := ℓ / k`. -/
theorem EDF.stop_card (E : EDF F f ℓ k) : E.output.card = ℓ / k :=
  sorry

/-- The initial factor set of a run is the singleton `{f}`. -/
theorem EDF.initial_eq_singleton (E : EDF F f ℓ k) : E.state 0 = {f} :=
  sorry

end EdFComplexity

end
