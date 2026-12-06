/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The finite-field computation model of §20 (`Remark 19.5.1`)

Shoup's §20 "Algorithms for finite fields" fixes, before any algorithm is stated, the standing
model in which the chapter's algorithms are analyzed:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 540.







This module owns the reusable carrier for that model: the `Type`-valued structure
`FiniteFieldComputationModel` records the source's explicit data — the characteristic `p`, the
exponent `w`, the cardinality `q`, and a random-element generator `ℕ → F` — together with the
`Prop`-valued consistency field `q = p ^ w`. The canonical finite-field mathematics beneath it is
reused from mathlib: `FiniteField.card` and `FiniteField.pow_finrank_eq_natCard` supply the
standard-form consequences exposed here as bridge lemmas. The structure floor
`mkFiniteFieldComputationModel`, the projection lemmas, the `_iff` spec bundle, and the bridges to
`Fintype.card F` and `Module.finrank (ZMod p) F` are the companion API consumed by the source-facing
entry of `Ch19/Remark_19_5_1.lean`.

## Translation

* `p`, `w`, `q` are explicit natural-number fields (the source's inputs available to algorithms),
  not typeclass search targets.
* The ambient field hypotheses `Field F`, `Finite F`, `CharP F p` stay typeclass assumptions, the
  level at which mathlib's finite-field API is stated (`Ch19/Exercise_19_4_6.lean` uses the same
  surface).
* Random-element generation is a plain generator `ℕ → F` counted as one operation in `F`; it is not
  modeled as a probability measure, since the source only requires the ability to generate random
  elements.
* The source's representation remark (as `Z_p` when `w = 1`, as `Z_p[X]/(f)` when `w > 1`) is
  expressed through the `w_eq_finrank` and `cardinality_eq_card` bridges rather than a bespoke
  representation type.
-/

public section

namespace Ch19

universe u

variable {p w : ℕ} {F : Type u} [Field F] [Finite F] [CharP F p]

/-- The standing computation model of §20 (`Remark 19.5.1`): a finite field `F` of characteristic
`p` and cardinality `q = p ^ w`, together with the explicit data the chapter's algorithms may use —
the numbers `p`, `w`, `q` and a random-element generator `ℕ → F`. The natural-number fields `p`,
`w`, `q` and the generator are the source's concrete data; the field `cardinality_eq_pow` records
the source's consistency condition `q = p ^ w`. Instances for `F` are supplied by the declaration's
own typeclass binders, so no instance declaration or registration refers to this structure. -/
structure FiniteFieldComputationModel (p w : ℕ) (F : Type u) [Field F] [Finite F] [CharP F p] where
  /-- The source's `q`: the cardinality of the finite field `F`. -/
  q : ℕ
  /-- The source's standing condition `q = p ^ w`: the cardinality is the `w`-th power of the
  characteristic. -/
  cardinality_eq_pow : q = p ^ w
  /-- The cardinality belongs to the actual field. -/
  cardinality_eq_natCard : q = Nat.card F
  /-- The source's "ability to generate random elements of `F`": a possible sequence of sampled elements. The actual uniform law and count
  are formalized in Assumption_19_5_1. -/
  randomElement : ℕ → F

/-- The structure floor of `FiniteFieldComputationModel`: build the §20 model from the explicit
characteristic `p`, exponent `w`, cardinality `q`, the consistency proof `q = p ^ w`, and a
random-element generator. No instance declaration or registration refers to
`FiniteFieldComputationModel`; the model is passed as an explicit parameter. -/
def mkFiniteFieldComputationModel (p w : ℕ) (F : Type u) [Field F] [Finite F] [CharP F p]
    (q : ℕ) (h : q = p ^ w) (hcard : q = Nat.card F) (gen : ℕ → F) : FiniteFieldComputationModel p w F where
  q := q
  cardinality_eq_pow := h
  cardinality_eq_natCard := hcard
  randomElement := gen

/-- Projection of the source's standing condition `q = p ^ w` from the §20 model. -/
theorem FiniteFieldComputationModel.cardinality_eq_pow_field
    (M : FiniteFieldComputationModel p w F) : M.q = p ^ w :=
  sorry

/-- The generator of `mkFiniteFieldComputationModel p w F q h hcard gen` is the supplied
function `gen`. -/
theorem mkFiniteFieldComputationModel_randomElement (p w : ℕ) (F : Type u) [Field F] [Finite F]
    [CharP F p] (q : ℕ) (h : q = p ^ w) (hcard : q = Nat.card F) (gen : ℕ → F) :
    (mkFiniteFieldComputationModel p w F q h hcard gen).randomElement = gen :=
  sorry

/-- The cardinality of `mkFiniteFieldComputationModel p w F q h hcard gen` is the supplied `q`. -/
theorem mkFiniteFieldComputationModel_cardinality (p w : ℕ) (F : Type u) [Field F] [Finite F]
    [CharP F p] (q : ℕ) (h : q = p ^ w) (hcard : q = Nat.card F) (gen : ℕ → F) :
    (mkFiniteFieldComputationModel p w F q h hcard gen).q = q :=
  sorry

/-- Bridge to mathlib's canonical cardinality: the model's `q` is the cardinality `Fintype.card F`
of the ambient finite field `F`. The source's `q` is the `Fintype.card F` of §7.7, with
`FiniteField.card` giving `Fintype.card F = p ^ w`. -/
theorem FiniteFieldComputationModel.cardinality_eq_card [Fintype F]
    (M : FiniteFieldComputationModel p w F) : M.q = Fintype.card F :=
  sorry

/-- Bridge to the canonical extension-degree form `w = [F : Z_p]`: under `Fact p.Prime` and
`Algebra (ZMod p) F`, the source's exponent `w` is `Module.finrank (ZMod p) F`, matching
`FiniteField.pow_finrank_eq_natCard` (`p ^ [F : Z_p] = Nat.card F`). -/
theorem FiniteFieldComputationModel.w_eq_finrank (M : FiniteFieldComputationModel p w F)
    [Fact p.Prime] [Algebra (ZMod p) F] [Module.Finite (ZMod p) F] :
    w = Module.finrank (ZMod p) F :=
  sorry

/-- The multi-condition spec bundle of the §20 model: `M` has `M.q = p ^ w` (the source's standing
condition) and `M.q = Fintype.card F` (its definition as the cardinality of `F`). Together these
expose the source's two defining clauses for the model's cardinality data. -/
theorem FiniteFieldComputationModel.spec [Fintype F] (M : FiniteFieldComputationModel p w F) :
    M.q = p ^ w ∧ M.q = Fintype.card F :=
  sorry

/-- Characterisation of membership in the §20 model surface: a pair `(q, gen)` occurs as the
cardinality and generator of some `FiniteFieldComputationModel p w F` exactly when `q = p ^ w` and
`gen : ℕ → F`. This exposes the concrete-data content of the carrier as an `↔` specification. -/
theorem mkFiniteFieldComputationModel_iff (p w : ℕ) (F : Type u) [Field F] [Finite F] [CharP F p]
    (q : ℕ) (gen : ℕ → F) :
    (∃ M : FiniteFieldComputationModel p w F, M.q = q ∧ M.randomElement = gen) ↔ q = p ^ w ∧ q = Nat.card F :=
  sorry

end Ch19
