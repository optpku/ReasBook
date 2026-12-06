/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_7_2
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Definition 16.7.3: least common multiples of polynomials

Source (Shoup, Definition 16.7.3). For `g h ∈ F[X]`, a common multiple of `g` and `h` is a
polynomial `m` with `g ∣ m` and `h ∣ m`; such an `m` is the least common multiple of `g` and `h`
if `m` is monic or zero and `m` divides every common multiple of `g` and `h`. The least common
multiple exists, is unique, is denoted `lcm(g, h)`, satisfies `lcm(g, 0) = 0`, and, when `g` and
`h` are both nonzero, is the unique monic polynomial of minimal degree divisible by both. For
every irreducible `p` it satisfies `ν_p (lcm(g, h)) = max (ν_p g) (ν_p h)` (equation (16.4)).

Translation. The common-multiple and divisibility-minimal relations are the predicates
`Polynomial.IsCommonMultiple` and `Polynomial.IsLCM`, stated over `[CommMonoidWithZero α]`
because they only use divisibility; the source's polynomial case is the specialization to
`F[X]`. They impose no normalization, following `Definition 16.17.2`, and the source's
monic-or-zero clause is kept as a separate condition where it is used. The canonical value is
mathlib's `GCDMonoid.lcm` under the polynomial instance `Polynomial.normalizedGcdMonoid`
(from `Mathlib/RingTheory/Polynomial/Content.lean`), which normalizes the lcm to be monic (or
zero); `Polynomial.lcm_spec` records that this value satisfies the source definition. The
minimal-degree characterization is the predicate `Polynomial.IsLeastDegreeCommonMultiple`, with
the two directions of the source characterization as companion theorems; it carries the source's
`g ≠ 0` and `h ≠ 0` hypotheses and measures degree of nonzero common multiples in `WithBot ℕ`. The
multiplicity is the chapter's `nu` of Proposition 16.7.1, valued in `WithTop ℕ` with
`ν_p 0 = ∞`.
-/

public section

variable {α : Type u} [CommMonoidWithZero α]

/-- **Definition 16.7.3 (1)** (common multiples): `m` is a common multiple of `g` and `h` when
`g ∣ m` and `h ∣ m`. -/
def Polynomial.IsCommonMultiple (g h m : α) : Prop :=
  g ∣ m ∧ h ∣ m

/-- Characterization of `Polynomial.IsCommonMultiple`: `m` is a common multiple of `g` and `h`
exactly when `g ∣ m` and `h ∣ m`. -/
theorem Polynomial.isCommonMultiple_iff (g h m : α) :
    Polynomial.IsCommonMultiple g h m ↔ g ∣ m ∧ h ∣ m :=
  sorry

/-- **Definition 16.7.3 (2)** (least common multiples): `m` is a least common multiple of `g`
and `h` when `m` is a common multiple of `g` and `h` and every common multiple of `g` and `h`
is a multiple of `m`. No monicity normalization is imposed; the source's "monic or zero" clause
is a separate condition. -/
def Polynomial.IsLCM (g h m : α) : Prop :=
  Polynomial.IsCommonMultiple g h m ∧
    ∀ e : α, Polynomial.IsCommonMultiple g h e → m ∣ e

/-- Characterization of `Polynomial.IsLCM`: `m` is a least common multiple of `g` and `h`
exactly when `g ∣ m`, `h ∣ m`, and every common multiple of `g` and `h` is a multiple of `m`. -/
theorem Polynomial.isLCM_iff (g h m : α) :
    Polynomial.IsLCM g h m ↔ g ∣ m ∧ h ∣ m ∧ ∀ e : α, g ∣ e → h ∣ e → m ∣ e :=
  sorry

/-- The two-element family relation `Ch16.IsLCMOf` of Definition 16.17.3, specialized to the
pair `g`, `h`, is the source's divisibility-minimal least common multiple relation. -/
theorem Polynomial.isLCM_iff_isLCMOf_pair (g h m : α) :
    Polynomial.IsLCM g h m ↔
      Ch16.IsLCMOf (fun i : Fin 2 ↦ if i = 0 then g else h) m :=
  sorry

/-- A least common multiple of `g` and `h` is a common multiple of `g` and `h`. -/
theorem Polynomial.IsLCM.isCommonMultiple {g h m : α} (hm : Polynomial.IsLCM g h m) :
    Polynomial.IsCommonMultiple g h m :=
  sorry

/-- A least common multiple of `g` and `h` is divisible by `g`. -/
theorem Polynomial.IsLCM.dvd_left {g h m : α} (hm : Polynomial.IsLCM g h m) : g ∣ m :=
  sorry

/-- A least common multiple of `g` and `h` is divisible by `h`. -/
theorem Polynomial.IsLCM.dvd_right {g h m : α} (hm : Polynomial.IsLCM g h m) : h ∣ m :=
  sorry

/-- Every common multiple of `g` and `h` is a multiple of any least common multiple of `g` and
`h`. -/
theorem Polynomial.IsLCM.dvd_of_commonMultiple {g h m e : α} (hm : Polynomial.IsLCM g h m)
    (he : Polynomial.IsCommonMultiple g h e) : m ∣ e :=
  sorry

/-- In a cancellative monoid with zero, any two least common multiples of `g` and `h` are
associated, hence unique up to a unit. -/
theorem Polynomial.IsLCM.associated {M : Type u} [CommMonoidWithZero M] [IsCancelMulZero M]
    {g h m m' : M} (hm : Polynomial.IsLCM g h m)
    (hm' : Polynomial.IsLCM g h m') : Associated m m' :=
  sorry

section GCD

/-- In a gcd monoid, the canonical `GCDMonoid.lcm g h` is a least common multiple of `g` and `h`
in the divisibility sense of Definition 16.7.3 (2), without any normalization claim. -/
theorem Polynomial.isLCM_of_lcm {N : Type u} [CommMonoidWithZero N] [GCDMonoid N] (g h : N) :
    Polynomial.IsLCM g h (GCDMonoid.lcm g h) :=
  sorry

end GCD

section Degree

variable {F : Type u} [Field F]

/-- **Definition 16.7.3 (3)** (nonzero least common multiple as minimal-degree monic polynomial):
for nonzero `g` and `h`, `m` is the least common multiple of `g` and `h` when `m` is monic, is
divisible by both `g` and `h`, and has degree at most that of each nonzero common
multiple. Zero is always a common multiple, but its degree is `⊥`. Equivalently,
minimality can be tested among monic common multiples (PDF p. 452). -/
def Polynomial.IsLeastDegreeCommonMultiple (g h m : Polynomial F) : Prop :=
  g ≠ 0 ∧ h ≠ 0 ∧ m.Monic ∧ Polynomial.IsCommonMultiple g h m ∧
    ∀ e : Polynomial F, e ≠ 0 → Polynomial.IsCommonMultiple g h e → m.degree ≤ e.degree

/-- Characterization of `Polynomial.IsLeastDegreeCommonMultiple`: for nonzero `g` and `h`, `m` is
monic, is a common multiple of `g` and `h`, and has minimal `Polynomial.degree` among the nonzero common
multiples. Nonvanishing of `g` and `h` is included in the predicate, and `m ≠ 0` need not be added
since it follows from `m.Monic`. -/
theorem Polynomial.isLeastDegreeCommonMultiple_iff (g h m : Polynomial F) :
    Polynomial.IsLeastDegreeCommonMultiple g h m ↔
      g ≠ 0 ∧ h ≠ 0 ∧ m.Monic ∧ g ∣ m ∧ h ∣ m ∧
        ∀ e : Polynomial F, e ≠ 0 → g ∣ e → h ∣ e → m.degree ≤ e.degree :=
  sorry

/-- Definition 16.7.3: for nonzero `g` and `h`, a least common multiple of `g` and `h` that is
monic is the monic polynomial of minimal `Polynomial.degree` among the nonzero common multiples. The zero
case is not part of this characterization: it is the separate clause `lcm(g, 0) = 0`. -/
theorem Polynomial.IsLCM.isLeastDegree_of_ne_zero {g h m : Polynomial F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hm : Polynomial.IsLCM g h m) (hmon : m.Monic) :
    Polynomial.IsLeastDegreeCommonMultiple g h m :=
  sorry

/-- Definition 16.7.3: for nonzero `g` and `h`, the unique (up to associates) least common
multiple is the monic polynomial of minimal `Polynomial.degree` divisible by both `g` and `h`.
Divisibility minimality is derived from the degree minimality: for a nonzero common multiple `e`
the degree comparison gives `m ∣ e`, and the zero common multiple is divisible by every `m`. -/
theorem Polynomial.isLCM_of_isLeastDegreeCommonMultiple {g h m : Polynomial F}
    (hmin : Polynomial.IsLeastDegreeCommonMultiple g h m) :
    Polynomial.IsLCM g h m :=
  sorry

variable [DecidableEq F]

/-- **Definition 16.7.3 (4)** (existence and value of the least common multiple): for `g h ∈ F[X]`
the canonical `GCDMonoid.lcm g h` (the monic-or-zero normalization of the lcm) is a least common
multiple of `g` and `h` in the sense of the source. -/
theorem Polynomial.lcm_spec (g h : Polynomial F) :
    Polynomial.IsLCM g h (GCDMonoid.lcm g h) ∧
      ((GCDMonoid.lcm g h).Monic ∨ GCDMonoid.lcm g h = 0) :=
  sorry


/-- The book's normalized least common multiple exists and is unique. -/
theorem Polynomial.existsUnique_normalizedLCM (g h : Polynomial F) :
    ∃! m : Polynomial F, Polynomial.IsLCM g h m ∧ (m.Monic ∨ m = 0) := sorry

/-- The canonical least common multiple in `F[X]` is monic or zero. -/
theorem Polynomial.monic_or_zero_lcm (g h : Polynomial F) :
    (GCDMonoid.lcm g h).Monic ∨ GCDMonoid.lcm g h = 0 :=
  sorry

/-- **Definition 16.7.3 (5)** (uniqueness and normal form): any least common multiple `m` of `g`
and `h` in `F[X]` is the normalization of the canonical value, `GCDMonoid.lcm g h = normalize m`. -/
theorem Polynomial.lcm_eq_normalize_value {g h m : Polynomial F}
    (hm : Polynomial.IsLCM g h m) (hmon : m.Monic ∨ m = 0) :
    GCDMonoid.lcm g h = normalize m :=
  sorry

/-- **Definition 16.7.3 (6)**: `lcm(g, 0) = 0` in `F[X]`. -/
theorem Polynomial.lcm_zero_right (g : Polynomial F) : GCDMonoid.lcm g 0 = 0 :=
  sorry

/-- `lcm(0, h) = 0` in `F[X]`, the symmetric companion of `lcm(g, 0) = 0`. -/
theorem Polynomial.lcm_zero_left (h : Polynomial F) : GCDMonoid.lcm 0 h = 0 :=
  sorry

/-- **Definition 16.7.3 (7)** (equation (16.4)): for `g h ∈ F[X]` and an irreducible
`p ∈ F[X]`, `ν_p (lcm(g, h)) = max (ν_p g) (ν_p h)`, where `ν_p = Polynomial.nu` is the
chapter multiplicity and the lcm is the canonical `GCDMonoid.lcm`. -/
theorem Polynomial.nu_lcm (g h p : Polynomial F) (hp : Irreducible p) :
    nu p (GCDMonoid.lcm g h) = max (nu p g) (nu p h) :=
  sorry

end Degree

end
