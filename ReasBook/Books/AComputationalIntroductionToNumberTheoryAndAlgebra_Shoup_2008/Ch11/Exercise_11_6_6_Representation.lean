/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.GCD.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1

/-!
# Representations of a group element with respect to `γ` and `α`

Source (Shoup, §11.3, Exercise 11.6.6): let `p` be a prime, `q` a prime dividing `p - 1`,
`γ ∈ Z_p^*` an element generating a subgroup `G` of `Z_p^*` of order `q`, and `α ∈ G`. For
`δ ∈ G`, a *representation of `δ` with respect to `γ` and `α`* is a pair of integers `(r, s)` with
`0 ≤ r < q`, `0 ≤ s < q`, such that `γ ^ r * α ^ s = δ`.

This module owns that data-bearing object as the bundled structure `DiscreteLog.Representation`
together with the reusable arithmetic helper `DiscreteLog.representationExponent` encoding the
source's `log_γ α = -r · s⁻¹ (mod q)`. The structure keeps the two exponents `r, s` as concrete
natural-number fields, the range conditions and the defining equation as `Prop`-valued fields, and
the whole datum in `Type`, because later items must observe *which* representation is supplied
(`(r, s)` is one of `q` noncanonical choices, never an inferred class). The owner is stated over an
arbitrary `CommGroup G`; the source's concrete setting is recovered by specialization at the use
site. The source-facing claims (a)–(d) live in the target file `Ch11.Exercise_11_6_6`; this module
only owns the reusable primitives and their companion API.

Statements only; the `Prop`-valued fields and companion lemmas have proof bodies exactly
`:= sorry`, while the `r`, `s` data are never deferred.
-/

@[expose] public section

namespace DiscreteLog

universe u

/-- A representation of the element `δ` with respect to `γ` and `α`. In the source's setting
`(r, s)` is a representation of `δ` when `0 ≤ r < q`, `0 ≤ s < q` and `γ ^ r * α ^ s = δ`. The
fields `r` and `s` are the source's exponents (here natural numbers, carrying the source's
nonnegativity), `r_lt`/`s_lt` are the range conditions, and `repr_eq` is the defining equation
`γ ^ r * α ^ s = δ`. The exponents are noncanonical choices, so this is a bundled `structure` in
`Type` with explicit data, never a class. -/
structure Representation {G : Type u} [CommGroup G] (γ α δ : G) (q : ℕ) where
  /-- The source's first exponent `r`. -/
  r : ℕ
  /-- The source's second exponent `s`. -/
  s : ℕ
  /-- The source's range condition `0 ≤ r < q`. -/
  r_lt : r < q
  /-- The source's range condition `0 ≤ s < q`. -/
  s_lt : s < q
  /-- The source's defining equation `γ ^ r * α ^ s = δ`. -/
  repr_eq : γ ^ r * α ^ s = δ

/-- The canonical constructor for a representation, filling every field from concrete input data
`(r, s)` together with the range conditions and the defining equation. This is the `def` companion
required for the structure owner: it returns real data and is not an instance declaration. -/
def Representation.mkRepresentation {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ} (r s : ℕ)
    (hr : r < q) (hs : s < q) (heq : γ ^ r * α ^ s = δ) : Representation γ α δ q where
  r := r
  s := s
  r_lt := hr
  s_lt := hs
  repr_eq := heq

/-- The source's pair `(r, s)` of a representation, as a plain pair in `ℕ × ℕ`: the pair view that
lets later items transport a representation without opening the structure. -/
def Representation.toProd {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ}
    (x : Representation γ α δ q) : ℕ × ℕ :=
  (x.r, x.s)

/-- The source's representation as raw data: package concrete exponents `(r, s)` together with their
range conditions and defining equation into a bundled `Representation`. This is the data-side
producer used when a computation returns a pair rather than proving one exists. -/
def bundledRepresentation {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ} {r s : ℕ}
    (hr : r < q) (hs : s < q) (heq : γ ^ r * α ^ s = δ) : Representation γ α δ q :=
  Representation.mkRepresentation r s hr hs heq

/-- Specification of `bundledRepresentation`: the packaged representation has exactly the input
exponents together with the input range and equation data. -/
theorem bundledRepresentation_spec {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ} {r s : ℕ}
    (hr : r < q) (hs : s < q) (heq : γ ^ r * α ^ s = δ) :
    (bundledRepresentation hr hs heq).r = r ∧ (bundledRepresentation hr hs heq).s = s ∧
      (bundledRepresentation hr hs heq).r_lt = hr ∧
        (bundledRepresentation hr hs heq).s_lt = hs ∧
          (bundledRepresentation hr hs heq).repr_eq = heq :=
  sorry

/-- The defining equation of a representation, recovered by projection: `γ ^ r * α ^ s = δ` for the
stored exponents. -/
theorem Representation.repr_eq_apply {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ}
    (x : Representation γ α δ q) :
    γ ^ x.r * α ^ x.s = δ :=
  x.repr_eq

/-- The source-semantic bundle for a representation: the two range conditions `0 ≤ r < q`,
`0 ≤ s < q` and the defining equation `γ ^ r * α ^ s = δ` hold simultaneously, exposing the
several defining conditions of the source's notion together. -/
theorem Representation.spec {G : Type u} [CommGroup G] {γ α δ : G} {q : ℕ}
    (x : Representation γ α δ q) :
    x.r < q ∧ x.s < q ∧ γ ^ x.r * α ^ x.s = δ :=
  ⟨x.r_lt, x.s_lt, x.repr_eq⟩

/-- Membership characterization of the source's notion: a pair `(r, s)` underlies a representation
of `δ` exactly when both coordinates are below `q` and the defining equation `γ ^ r * α ^ s = δ`
holds. -/
theorem representation_mk_iff {G : Type u} [CommGroup G] {γ α δ : G} {q r s : ℕ} :
    (∃ x : Representation γ α δ q, x.r = r ∧ x.s = s) ↔
      r < q ∧ s < q ∧ γ ^ r * α ^ s = δ :=
  sorry

/-- The source's exponent `log_γ α` read off a representation: for a representation `(r, s)` of a
`q`-th root of unity with `s` a unit modulo `q`, the discrete logarithm of `α` to base `γ` is
`-r · s⁻¹ (mod q)`. This named helper is the reusable owner of that exponent for the "efficiently
compute `log_γ α`" claims; it normalizes the signed Bézout coefficient `Nat.gcdA s q` of `s` modulo
`q` with `Int.emod`, so the value lies in `{0, …, q - 1}` and `s · representationExponent r s q`
agrees with `-r` modulo `q`. -/
def representationExponent (r s q : ℕ) : ℕ :=
  (-(r : ℤ) * Nat.gcdA s q).emod q |>.toNat

/-- The named exponent `representationExponent r s q` is a genuine residue representative
`{0, …, q - 1}` of `log_γ α` whenever `q > 0`. -/
theorem representationExponent_lt (r s q : ℕ) (hq : 0 < q) :
    representationExponent r s q < q :=
  sorry

/-- The bridge from the named exponent to the source's `ℤ_q` discrete logarithm: if `s` is a unit
modulo a positive `q`, then `representationExponent r s q`, viewed in `ℤ_q`, is `-r · s⁻¹`, i.e.
`(s : ZMod q) * (representationExponent r s q : ZMod q) = -(r : ZMod q)`. This is the defining
relation behind the source's `log_γ α = -r · s⁻¹ (mod q)`. -/
theorem representationExponent_spec (r s q : ℕ) (hq : 0 < q) (h : Nat.Coprime s q) :
    (s : ZMod q) * (representationExponent r s q : ZMod q) = -(r : ZMod q) :=
  sorry

/-- The part (b) computed value `γ ^ r * (α ^ s)⁻¹`: the group element realizing `log_γ α` read off
a representation `(r, s)` of `1`. It is an explicit product of a power and an inverse power, so it
is available for every pair, with no coprimality or nonvanishing hypothesis. -/
def partBSolution {G : Type u} [CommGroup G] (α γ : G) (r s : ℕ) : G :=
  γ ^ r * (α ^ s)⁻¹

/-- Correctness of the part (b) value: if `(r, s)` represents `1` (`γ ^ r * α ^ s = 1`) and `α` has
order `q = orderOf γ > 0`, then `γ ^ r * (α ^ s)⁻¹ = α`, so exponentiating `γ` by the computed
logarithm recovers `α`. -/
theorem partBSolution_eq_alpha {G : Type u} [CommGroup G] {γ α : G} {q r s : ℕ} (hq : 0 < q)
    (hαorder : orderOf α = q) (heq : γ ^ r * α ^ s = 1) :
    partBSolution α γ r s = α :=
  sorry

end DiscreteLog
