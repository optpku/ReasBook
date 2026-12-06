/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Separating sets and the Frobenius trace map of §20.6

Reusable foundation for `Ch20/Exercise_20_7_2.lean` (pipeline label `Exercise 20.7.2`, printed as
Exercise 20.15 of Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.6
"Deterministic factorization algorithms"). The whole of §20.6 works with a fixed intermediate field
`F⁰` with `Z_p ⊆ F⁰ ⊆ F`, where `F` is a finite field regarded as a `Z_p`-vector space with basis
`ε₁, …, ε_w` (`w = dim_{Z_p} F`). By default here `F⁰ = Z_p`.

Source Exercise 20.14 fixes `f = f₁ ⋯ f_r`, the `fᵢ` distinct monic irreducibles in `F[X]`,
`ℓ = deg f`, and calls `S = {λ₁, …, λ_s}`, with each `λ_u ∈ F[X]` of `deg λ_u < ℓ`, a *separating
set for `f` over `F⁰`* when

* for `i = 1, …, r` and `u = 1, …, s` there is `c_{ui} ∈ F⁰` with `λ_u ≡ c_{ui} (mod fᵢ)`, and
* for every pair of distinct indices `i < j` there is `u` with `c_{ui} ≠ c_{uj}`.

The Λ-family `λ` and the constant family `c` are exactly the observable data of a separating set, so
they are owned here as the fields of the bundled `SeparatingSet`; the two bullet conditions are the
`isConstMod` and `separates` proof fields, and the degree bound is `degree_lt`. The unbundled
predicate `IsSeparatingSet` is the form consumed by theorem hypotheses, and `IsSeparatingSet.iff`
is the bundle/unbundle bridge.

Exercise 20.7.2 then forms the set `S′ := { Σ_{i=0}^{w-1} (ε_j λ)^{p^i} mod f : 1 ≤ j ≤ w, λ ∈ S }`
and shows that it is a separating set for `f` over `Z_p`. The concrete set-builder `S′` is owned
here as the data-bearing def `traceBasis`: the `j`-th coordinate family
`λ ↦ Σ_{i<w} (ε_j λ)^{p^i} mod f` is the trace of the point `ε_j λ` of the `p`-power Frobenius
orbit of `λ` read around the basis `ε`. The `p^i`-powers are the iterated Frobenius
`iterateFrobenius`, the reduction `mod f` is `Polynomial.mod`, and the constants `c ∈ Z_p` are
written inside `F` through `algebraMap (ZMod p) F`.

The main source claim (`traceBasis` is separating over `Z_p`) and the operation count
`O (|S| ℓ² len p w (w − 1))` are stated in the item file.
-/

open Polynomial
open scoped Polynomial BigOperators

public section

universe u

namespace FiniteFieldFactor

open Module

variable {p w : ℕ} {F : Type} {ι κ : Type}

/-- A separating set for `f` over `Z_p` (source Exercise 20.14, written with an arbitrary list of
distinct monic irreducible factors `f i` rather than the literal product `f = f₁ ⋯ f_r`).

The fields are the observable data and the defining conditions of the source's
`S = {λ₁, …, λ_s}`: `family` is the (finite) family of polynomials `λ`, `degree_lt` is the source
bound `deg λ_u < ℓ`, `c u i` is the constant `c_{ui} ∈ Z_p` of the first bullet, `isConstMod` is the
congruence `λ_u ≡ c_{ui} (mod f i)`, and `separates` is the second bullet: distinct factors are
separated by some member of the family. -/
structure SeparatingSet (ι : Type) (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (ZMod p) F] (ℓ : ℕ) {κ : Type} (f : κ → F[X]) where
  /-- The family of polynomials `λ_u ∈ F[X]` constituting the set `S`. -/
  family : ι → F[X]
  /-- The source degree bound `deg λ_u < ℓ`, with `ℓ = deg f`. -/
  degree_lt : ∀ u, (family u).natDegree < ℓ
  /-- The constants `c_{ui} ∈ Z_p` attached to `λ_u` and the factor `f i`. -/
  c : ι → κ → ZMod p
  /-- The source congruence `λ_u ≡ c_{ui} (mod f i)`, i.e.
  `λ_u % f i = C (algebraMap (ZMod p) F (c_{ui}))`, the constant `c_{ui} ∈ Z_p` read in `F`. -/
  isConstMod : ∀ u i, family u % f i = C (algebraMap (ZMod p) F (c u i))
  /-- The source separation condition: distinct factors are distinguished by constants `c_{ui}`. -/
  separates : ∀ i j, i ≠ j → ∃ u, c u i ≠ c u j

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (ZMod p) F] in
/-- Constructor for `SeparatingSet` from the two source conditions: the constant family `c` with its
congruences `λ_u ≡ c_{ui} (mod f i)` and the pairwise separation of the distinct factors. -/
def SeparatingSet.ofConstants {ℓ : ℕ} {f : κ → F[X]} {ι : Type} (lam : ι → F[X])
    (hdeg : ∀ u, (lam u).natDegree < ℓ) (c : ι → κ → ZMod p)
    (hmod : ∀ u i, lam u % f i = C (algebraMap (ZMod p) F (c u i)))
    (hsep : ∀ i j, i ≠ j → ∃ u, c u i ≠ c u j) : SeparatingSet p F (ι := ι) ℓ f where
  family := lam
  degree_lt := hdeg
  c := c
  isConstMod := hmod
  separates := hsep

variable {p : ℕ} {F : Type} in
/-- Projection of the source degree bound from a separating set: `deg λ_u < ℓ`, one half of the
source's "each `λ_u ∈ F[X]` with `deg λ_u < ℓ`". -/
theorem SeparatingSet.degree_lt' [Fact p.Prime] [Field F] [Algebra (ZMod p) F] {ℓ : ℕ}
    {f : κ → F[X]} (S : SeparatingSet p F (ι := ι) ℓ f) (u : ι) : (S.family u).natDegree < ℓ :=
  S.degree_lt u

variable {p : ℕ} {F : Type} in
/-- The first bullet of the source definition, as a projection: `λ_u ≡ c_{ui} (mod f i)`, with
`c_{ui} ∈ Z_p` read inside `F` through `algebraMap (ZMod p) F`. -/
theorem SeparatingSet.isConstMod_apply [Fact p.Prime] [Field F] [Algebra (ZMod p) F] {ℓ : ℕ}
    {f : κ → F[X]} (S : SeparatingSet p F (ι := ι) (κ := κ) ℓ f) (u : ι) (i : κ) :
    S.family u % f i = C (algebraMap (ZMod p) F (S.c u i)) :=
  S.isConstMod u i

variable {p : ℕ} {F : Type} in
/-- The second bullet of the source definition, as a projection: for distinct factors `f i`, `f j`
some member of the family has `c_{ui} ≠ c_{uj}`. -/
theorem SeparatingSet.separates_apply [Fact p.Prime] [Field F] [Algebra (ZMod p) F] {ℓ : ℕ}
    {f : κ → F[X]} (S : SeparatingSet p F (ι := ι) (κ := κ) ℓ f) {i j : κ} (hij : i ≠ j) :
    ∃ u : ι, S.c u i ≠ S.c u j :=
  S.separates i j hij

variable (p : ℕ) (F : Type) in
/-- The unbundled form of "`λ` is a separating set for `f` over `Z_p`" (source Exercise 20.14), for
consumers that only need to assert existence of the constants `c_{ui}` rather than carry them. -/
def IsSeparatingSet [Fact p.Prime] [Field F] [Algebra (ZMod p) F] {ℓ : ℕ} {f : κ → F[X]}
    (lam : ι → F[X]) : Prop :=
  ∃ c : ι → κ → ZMod p, (∀ u : ι, (lam u).natDegree < ℓ) ∧
    (∀ u i, lam u % f i = C (algebraMap (ZMod p) F (c u i))) ∧
      (∀ i j, i ≠ j → ∃ u : ι, c u i ≠ c u j)

variable {p : ℕ} {F : Type} in
/-- Bundle/unbundle bridge for separating sets: a family `λ` satisfies the unbundled condition
`IsSeparatingSet` over `Z_p` exactly when it carries the bundled data of a `SeparatingSet`. -/
theorem IsSeparatingSet.iff [Fact p.Prime] [Field F] [Algebra (ZMod p) F] {ℓ : ℕ}
    {f : κ → F[X]} (lam : ι → F[X]) :
    IsSeparatingSet p F (κ := κ) (ℓ := ℓ) (f := f) lam ↔
      Nonempty (SeparatingSet p F (ι := ι) ℓ f) :=
  sorry

variable (p : ℕ) (F : Type) in
/-- The concrete set `S′` of source Exercise 20.7.2: for a finite set `t` of pairs `(j, λ)` with
`j : Fin w` (standing for the basis vector `ε_j`, `1 ≤ j ≤ w`) and `λ` a member of the separating
set, the polynomial `Σ_{i=0}^{w-1} (ε_j λ)^{p^i} mod f`.

The power `(ε_j λ)^{p^i}` is the iterated Frobenius `iterateFrobenius F p i`, and the reduction
`mod f` is `Polynomial.mod`. The source set is recovered as `traceBasis p F ε f S (univ ×ˢ univ)`.
-/
noncomputable def traceBasis [Fact p.Prime] [Field F] [Algebra (ZMod p) F] [DecidableEq F[X]]
    (ε : Basis (Fin w) (ZMod p) F)
    {ℓ : ℕ} {f : F[X]} (S : SeparatingSet p F (ι := ι) ℓ fun _ : PUnit => f) :
    Finset (Fin w × ι) → Finset F[X] :=
  fun t => t.image fun u ↦ (∑ i ∈ Finset.range w, (C (ε u.1) * S.family u.2) ^ p ^ i) % f

variable {p : ℕ} {F : Type} in
/-- Membership in the concrete set `S′` of source Exercise 20.7.2: `x ∈ traceBasis p F ε f S t`
exactly when `x` is the reduction `mod f` of the Frobenius trace `Σ_{i<w} (ε_j λ)^{p^i}` for some
basis index `j` and some member `λ` of the separating set. -/
theorem mem_traceBasis [Fact p.Prime] [Field F] [Algebra (ZMod p) F] [DecidableEq F[X]]
    (ε : Basis (Fin w) (ZMod p) F)
    {ℓ : ℕ} {f : F[X]} (S : SeparatingSet p F (ι := ι) ℓ fun _ : PUnit => f)
    (t : Finset (Fin w × ι)) (x : F[X]) :
    x ∈ traceBasis p F ε S t ↔
      ∃ u ∈ t, (∑ i ∈ Finset.range w, (C (ε u.1) * S.family u.2) ^ p ^ i) % f = x :=
  sorry

variable {p : ℕ} {F : Type} in
/-- The Frobenius trace used to build `S′`: `tr λ := Σ_{i<w} (ε_j λ)^{p^i} mod f`, a polynomial of
degree `< ℓ` because `mod f` reduces against `f` of degree `ℓ`. This is the `(j, λ)`-th member of
the source set `S′` and is what makes `S′` a legitimate candidate separating set. -/
theorem traceBasis_natDegree_lt [Fact p.Prime] [Field F] [Algebra (ZMod p) F]
    (ε : Basis (Fin w) (ZMod p) F) {ℓ : ℕ} {f : F[X]}
    (S : SeparatingSet p F (ι := ι) ℓ fun _ : PUnit => f) (j : Fin w) (u : ι) :
    ((∑ i ∈ Finset.range w, (C (ε j) * S.family u) ^ p ^ i) % f).natDegree < ℓ :=
  sorry

variable {p : ℕ} {F : Type} in
/-- The source's `|S|`, read off the observable data: the finite family `λ_u` of a separating set
has at most `|ι|` members, so the source set-carrier `{λ₁, …, λ_s}` is a finite family of size
`s ≤ |ι|`. -/
theorem SeparatingSet.card_family_image [Fact p.Prime] [Field F] [Algebra (ZMod p) F]
    [Fintype ι] [DecidableEq F[X]] {ℓ : ℕ} {f : κ → F[X]} (S : SeparatingSet p F (ι := ι) ℓ f) :
    (Finset.univ.image S.family : Finset F[X]).card ≤ Fintype.card ι :=
  sorry

/-! ## Separating sets over an intermediate field

Exercise 20.15 uses the separating sets of Exercise 20.14 over the full field `F` (the constants
`c_{ui}` lie in `F`, not only in `Z_p`); the over-`Z_p` owner `SeparatingSet` above is the
specialisation `F⁰ = Z_p`. -/

variable {F : Type}

/-- A separating set for `f` over the intermediate field `F` itself (source Exercise 20.14 with
`F⁰ = F`): the family `λ_u` with `deg λ_u < ℓ`, constants `c_{ui} ∈ F` with
`λ_u ≡ c_{ui} (mod f i)`, and distinct factors separated by some constant `c_{ui}`. -/
structure SeparatingSetOver (ι : Type) [Field F] (ℓ : ℕ) {κ : Type} (f : κ → F[X]) where
  /-- The family of polynomials `λ_u ∈ F[X]` constituting the set `S`. -/
  family : ι → F[X]
  /-- The source degree bound `deg λ_u < ℓ`, with `ℓ = deg f`. -/
  degree_lt : ∀ u, (family u).natDegree < ℓ
  /-- The constants `c_{ui} ∈ F` attached to `λ_u` and the factor `f i`. -/
  c : ι → κ → F
  /-- The source congruence `λ_u ≡ c_{ui} (mod f i)`. -/
  isConstMod : ∀ u i, family u % f i = C (c u i)
  /-- The source separation condition: distinct factors are distinguished by constants `c_{ui}`. -/
  separates : ∀ i j, i ≠ j → ∃ u, c u i ≠ c u j

variable [Field F] in
/-- Constructor for `SeparatingSetOver` from the two source conditions of Exercise 20.14. -/
def SeparatingSetOver.ofConstants {ℓ : ℕ} {f : κ → F[X]} {ι : Type} (lam : ι → F[X])
    (hdeg : ∀ u, (lam u).natDegree < ℓ) (c : ι → κ → F)
    (hmod : ∀ u i, lam u % f i = C (c u i)) (hsep : ∀ i j, i ≠ j → ∃ u, c u i ≠ c u j) :
    SeparatingSetOver (F := F) ι ℓ f where
  family := lam
  degree_lt := hdeg
  c := c
  isConstMod := hmod
  separates := hsep

variable [Field F] in
/-- The unbundled form of the source condition "`lam` is a separating set over `F`" for the family
`f` of factors, including the source degree bound `deg lam u < deg`: there are constants
`c u i ∈ F` with `lam u ≡ c u i (mod f i)` that separate distinct factors, and no member
`lam u` has degree `deg` or more. This is the `Prop`-valued theorem-hypothesis view of
`SeparatingSetOver`. -/
def IsSeparatingSetOver {ι κ : Type} (deg : ℕ) (f : κ → F[X]) (lam : ι → F[X]) : Prop :=
  ∃ c : ι → κ → F, (∀ u i, lam u % f i = C (c u i)) ∧
    (∀ i j, i ≠ j → ∃ u, c u i ≠ c u j) ∧ ∀ u, (lam u).natDegree < deg

variable [Field F] in
/-- Constructor for `IsSeparatingSetOver` from constants `c u i ∈ F` that are congruent to `lam u`
modulo each `f i`, separate distinct factors, together with the source degree bound. -/
theorem IsSeparatingSetOver.ofConstants {ι κ : Type} {deg : ℕ} {f : κ → F[X]} (lam : ι → F[X])
    (c : ι → κ → F) (hmod : ∀ u i, lam u % f i = C (c u i))
    (hsep : ∀ i j, i ≠ j → ∃ u, c u i ≠ c u j) (hdeg : ∀ u, (lam u).natDegree < deg) :
    IsSeparatingSetOver (F := F) deg f lam :=
  ⟨c, hmod, hsep, hdeg⟩

variable [Field F] in
/-- Bridge between the unbundled separating-set predicate and the data-carrying owner: a family
of polynomials satisfying the unbundled conditions over `F`, including the degree bound below `ℓ`,
is exactly the family of some `SeparatingSetOver`. -/
theorem isSeparatingSetOver_iff_nonempty {ι κ : Type} {ℓ : ℕ} {f : κ → F[X]}
    (lam : ι → F[X]) :
    IsSeparatingSetOver (F := F) ℓ f lam ↔
      Nonempty (SeparatingSetOver (F := F) ι ℓ f) :=
  sorry

variable [Field F] in
/-- Projection of the source degree bound of `IsSeparatingSetOver`. -/
theorem IsSeparatingSetOver.degree_lt {ι κ : Type} {ℓ : ℕ} {f : κ → F[X]} {lam : ι → F[X]}
    (h : IsSeparatingSetOver (F := F) ℓ f lam) (u : ι) :
    (lam u).natDegree < ℓ :=
  sorry

variable [Field F] in
/-- Projection of the congruence condition of `IsSeparatingSetOver`: `u`'s member is congruent to
a constant of `F` modulo `f i`. -/
theorem IsSeparatingSetOver.isConstMod {ι κ : Type} {ℓ : ℕ} {f : κ → F[X]} {lam : ι → F[X]}
    (h : IsSeparatingSetOver (F := F) ℓ f lam) (u : ι) (i : κ) :
    ∃ c : F, lam u % f i = C c :=
  sorry

variable [Field F] in
/-- Projection of the separation condition of `IsSeparatingSetOver`: distinct factors are
distinguished by the constants modulo `f i` and `f j`. -/
theorem IsSeparatingSetOver.separates {ι κ : Type} {ℓ : ℕ} {f : κ → F[X]} {lam : ι → F[X]}
    (h : IsSeparatingSetOver (F := F) ℓ f lam) {i j : κ} (hij : i ≠ j) :
    ∃ u : ι, ∃ c d : F, lam u % f i = C c ∧ lam u % f j = C d ∧ c ≠ d :=
  sorry

variable [Field F] in
/-- Projection of the source degree bound from a separating set over `F`. -/
theorem SeparatingSetOver.degree_lt' {ℓ : ℕ} {f : κ → F[X]}
    (S : SeparatingSetOver (F := F) ι ℓ f) (u : ι) : (S.family u).natDegree < ℓ :=
  S.degree_lt u

variable [Field F] in
/-- Projection of the first bullet of Exercise 20.14 for a separating set over `F`. -/
theorem SeparatingSetOver.isConstMod_apply {ℓ : ℕ} {f : κ → F[X]}
    (S : SeparatingSetOver (F := F) ι ℓ f) (u : ι) (i : κ) :
    S.family u % f i = C (S.c u i) :=
  S.isConstMod u i

variable [Field F] in
/-- Projection of the second bullet of Exercise 20.14 for a separating set over `F`. -/
theorem SeparatingSetOver.separates_apply {ℓ : ℕ} {f : κ → F[X]}
    (S : SeparatingSetOver (F := F) ι ℓ f) {i j : κ} (hij : i ≠ j) :
    ∃ u : ι, S.c u i ≠ S.c u j :=
  S.separates i j hij

variable {p : ℕ} [Field F] in
/-- A separating set over `F` whose constants happen to lie in `Z_p` is a separating set over `Z_p`
(the specialisation `F⁰ = Z_p` of Exercise 20.14). -/
noncomputable def SeparatingSetOver.toPrime [Fact p.Prime] [Algebra (ZMod p) F] {κ ι : Type} {ℓ : ℕ}
    {f : κ → F[X]} (S : SeparatingSetOver (F := F) ι ℓ f)
    (hz : ∀ u i, ∃ a : ZMod p, S.c u i = algebraMap (ZMod p) F a) :
    SeparatingSet p F (ι := ι) ℓ f :=
  SeparatingSet.ofConstants (p := p) (F := F) (ι := ι) (κ := κ) (ℓ := ℓ) (f := f)
    S.family S.degree_lt (fun u i ↦ Classical.choose (hz u i))
    (fun u i ↦ by rw [S.isConstMod u i, ← Classical.choose_spec (hz u i)]) (hsep := fun i j hij ↦ by
      obtain ⟨u, hu⟩ := S.separates i j hij
      refine ⟨u, fun h ↦ hu ?_⟩
      rw [Classical.choose_spec (hz u i), Classical.choose_spec (hz u j), ← h])

/-! ## The concrete trace `S′` over an intermediate field

The source's `S′` for Exercise 20.15 is built from a separating set over `F`, not over `Z_p`; the
data owner and the set live here so that both source clauses (separation and operation count) use
one definition. -/

variable {p : ℕ} {F : Type}

/-- The `(j, λ)`-th member of the source set
`S′ := { Σ_{i=0}^{w-1} (ε_j λ)^{p^i} mod f }` of Exercise 20.7.2: the Frobenius trace of the point
`ε_j · λ` of `F`, reduced `mod f`. Here `ε_j` is the basis vector `ε j` read in `F` and in `F[X]`
through `C`, and `(ε_j λ)^{p^i}` is the `p^i`-th power, i.e. the `i`-fold application of the
Frobenius endomorphism `x ↦ x ^ p`, formed as a repeated `Polynomial` power. -/
noncomputable def frobTrace (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (ZMod p) F]
    [DecidableEq F[X]] (κ : Type) [Fintype κ] (f : κ → F[X]) {ι : Type} {w : ℕ}
    (ε : Basis (Fin w) (ZMod p) F)
    (lam : ι → F[X]) (u : Fin w × ι) : F[X] :=
  (∑ i ∈ Finset.range w, (C (ε u.1) * lam u.2) ^ p ^ i) % (Finset.univ : Finset κ).prod f

/-- The concrete set `S′` of source Exercise 20.7.2, the image of the trace map `frobTrace` over all
basis vectors `ε_j` (`1 ≤ j ≤ w`) and all members `λ_u` of the raw family `lam`. Specialising
`lam` to the family `S.family` of a `SeparatingSetOver` recovers the source set built from `S`. -/
noncomputable def traceBasisSet (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (ZMod p) F]
    [DecidableEq F[X]] (κ : Type) [Fintype κ] (f : κ → F[X]) {ι : Type} [Fintype ι] {w : ℕ}
    (ε : Basis (Fin w) (ZMod p) F) (lam : ι → F[X]) : Finset F[X] :=
  Finset.univ.image fun u : Fin w × ι ↦ frobTrace p F κ f (ι := ι) ε lam (u : Fin w × ι)

/-- Membership in the concrete set `S′`: `x ∈ traceBasisSet ε lam` exactly when `x` is the Frobenius
trace `Σ_{i<w} (ε_j λ_u)^{p^i} mod f` of some basis vector `ε_j` and some member `λ_u` of the
family `lam`. -/
theorem mem_traceBasisSet (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (ZMod p) F]
    [DecidableEq F[X]] (κ : Type) [Fintype κ] (f : κ → F[X]) {ι : Type} [Fintype ι] {w : ℕ}
    (ε : Basis (Fin w) (ZMod p) F) (lam : ι → F[X]) (x : F[X]) :
    x ∈ traceBasisSet p F κ f ε lam ↔
      ∃ u : Fin w × ι, frobTrace p F κ f (ι := ι) ε lam (u : Fin w × ι) = x :=
  sorry

/-- The concrete set `S′` built from a bundled separating set `S` over `F` is exactly the image of
the trace map over the raw family `S.family`. -/
theorem traceBasisSet_family (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (ZMod p) F]
    [DecidableEq F[X]] {ℓ : ℕ} (κ : Type) [Fintype κ] (f : κ → F[X]) {ι : Type} [Fintype ι]
    {w : ℕ}
    (ε : Basis (Fin w) (ZMod p) F) (S : SeparatingSetOver (F := F) ι ℓ f) :
    traceBasisSet p F κ f ε S.family =
      Finset.univ.image fun u : Fin w × ι ↦ frobTrace p F κ f ε S.family u :=
  sorry

/-! ## The source family, set and cost of `S′` -/

/-- The family form of the source set `S′` of Exercise 20.7.2: the member attached to the basis
vector `ε_j` (`j : Fin w`, standing for `1 ≤ j ≤ w`) and the member `λ_u` of the family is
`Σ_{i=0}^{w-1} (ε_j λ_u)^{p^i} mod f`, i.e. the Frobenius trace `frobTrace`. Its finite image is the
concrete set `traceBasisSet`. -/
noncomputable def traceBasisFamily (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (ZMod p) F] [DecidableEq F[X]] (κ : Type) [Fintype κ] (f : κ → F[X])
    {ι : Type} {w : ℕ} (ε : Basis (Fin w) (ZMod p) F) (lam : ι → F[X]) : Fin w × ι → F[X] :=
  fun u ↦ frobTrace p F κ f ε lam u

/-- Definitional characterisation of `traceBasisFamily`: the `(j, λ_u)`-th member of `S′` is the
reduction `mod f` of `Σ_{i<w} (ε_j λ_u)^{p^i}`. -/
theorem traceBasisFamily_apply (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (ZMod p) F] [DecidableEq F[X]] (κ : Type) [Fintype κ] (f : κ → F[X])
    {ι : Type} {w : ℕ} (ε : Basis (Fin w) (ZMod p) F) (lam : ι → F[X]) (u : Fin w × ι) :
    traceBasisFamily p F κ f ε lam u =
      (∑ i ∈ Finset.range w, (C (ε u.1) * lam u.2) ^ p ^ i) %
        (Finset.univ : Finset κ).prod f :=
  sorry

/-- The source cost formula `|S| ℓ² len(p) w (w − 1)` of Exercise 20.7.2 (in real numbers, for the
asymptotic statement in `w`): `|S|` is the number of members of the family, `len p` is the bit length
`Nat.size p`, `ℓ = deg f`, and `w = dim_{Z_p} F`. -/
noncomputable def traceBasisCost (s deg p w : ℕ) : ℝ :=
  (((s : ℝ) * (deg : ℝ) ^ 2) * (Nat.size p : ℝ)) * ((w : ℝ) * ((w : ℝ) - 1))

/-- The explicit operation count in `F` of the construction of `S′`: `|S|` members times `w` basis
vectors times `w − 1` Frobenius raises, each raise and its reduction `mod f` costing at most `ℓ²`
operations. This is `traceBasisCost` with the factor `len p` omitted, i.e. `len p = 1`. -/
noncomputable def traceBasisOpCount (s deg w : ℕ) : ℝ :=
  ((s : ℝ) * (deg : ℝ) ^ 2) * ((w : ℝ) * ((w : ℝ) - 1))

/-- Consistency of the two operation-count owners: when `len p ≥ 1` (in particular for `p ≥ 1`) the
explicit count is bounded by the source's cost formula. -/
theorem traceBasisOpCount_le_cost {s deg p w : ℕ} (h : 1 ≤ Nat.size p) :
    traceBasisOpCount s deg w ≤ traceBasisCost s deg p w :=
  sorry

end FiniteFieldFactor
