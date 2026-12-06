/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Counting roots of a polynomial in a finite commutative ring

For a polynomial `p` over a finite commutative ring `R`, this module owns the concrete root count
`Ch10.rootsCount R p`, the cardinality of `{x : R | p.IsRoot x}`, and its specialization
`Ch10.rootsCountMod f m`, the source's `ω_f(m)` for an integer polynomial `f`, i.e. the number of
integers `t ∈ {0, …, m - 1}` with `f(t) ≡ 0 (mod m)`.
-/

@[expose] public section

namespace Ch10

universe u

open Polynomial

/-- The number of roots of a polynomial `p` over a finite commutative ring `R`, i.e. the cardinality
of `{x : R | p.IsRoot x}`. -/
noncomputable def rootsCount (R : Type u) [CommRing R] [Fintype R] [DecidableEq R]
    (p : R[X]) : ℕ :=
  (Finset.univ.filter fun x : R ↦ p.IsRoot x).card

/-- The root count of `p` is the cardinality of its root set. -/
theorem rootsCount_eq_natCard {R : Type u} [CommRing R] [Fintype R] [DecidableEq R]
    (p : R[X]) :
    rootsCount R p = (Finset.univ.filter fun x : R ↦ p.IsRoot x).card :=
  sorry

/-- The root count of `p` is the number of `x : R` with `p.eval x = 0`. -/
theorem rootsCount_eq_card {R : Type u} [CommRing R] [Fintype R] [DecidableEq R]
    (p : R[X]) :
    rootsCount R p = (Finset.univ.filter fun x : R ↦ p.eval x = 0).card :=
  sorry

/-- A nonzero polynomial over an integral domain has at most `natDegree` roots in that domain;
in particular the root count of a nonzero integer polynomial is bounded by its degree. -/
theorem rootsCount_int_le_natDegree (p : ℤ[X]) (hp : p ≠ 0) :
    p.roots.toFinset.card ≤ p.natDegree :=
  sorry

/-- `passCountMod f m` is `1` when `f` vanishes modulo `m` at `t`, and `0` otherwise; summing it
over `t ∈ {0, …, m - 1}` counts the residue classes `t` with `(m : ℤ) ∣ f(t)`, i.e.
`f(t) ≡ 0 (mod m)`. -/
noncomputable def passCountMod (f : ℤ[X]) (m t : ℕ) : ℕ :=
  if (m : ℤ) ∣ Polynomial.eval ((t : ℕ) : ℤ) f then 1 else 0

/-- The source congruence form of `ω_f`: `ω_f(m)` is the number of integers
`t ∈ {0, …, m - 1}` with `f(t) ≡ 0 (mod m)`, i.e. with `(m : ℤ) ∣ f(t)`. -/
noncomputable def rootsCountMod (f : ℤ[X]) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun t : ℕ ↦ (m : ℤ) ∣ Polynomial.eval ((t : ℕ) : ℤ) f).card

/-- The modular root count `ω_f(m)` is the explicit filtered cardinality of the integers
`t ∈ {0, …, m - 1}` at which `(m : ℤ)` divides `f(t)`, i.e. `f(t) ≡ 0 (mod m)`. -/
theorem rootsCountMod_eq_card (f : ℤ[X]) (m : ℕ) :
    rootsCountMod f m =
      ((Finset.range m).filter fun t : ℕ ↦ (m : ℤ) ∣ Polynomial.eval ((t : ℕ) : ℤ) f).card :=
  sorry

/-- The modular root count `ω_f(m)` is the sum of the vanishing indicators `passCountMod f m` over
the integers `t ∈ {0, …, m - 1}`. -/
theorem rootsCountMod_eq_sum (f : ℤ[X]) (m : ℕ) :
    rootsCountMod f m = ∑ t ∈ Finset.range m, passCountMod f m t :=
  sorry

/-- A vanishing indicator equals `1` exactly when `(m : ℤ)` divides `f(t)`, i.e.
`f(t) ≡ 0 (mod m)`. -/
theorem passCountMod_eq_one_iff {f : ℤ[X]} {m t : ℕ} :
    passCountMod f m t = 1 ↔ (m : ℤ) ∣ Polynomial.eval ((t : ℕ) : ℤ) f :=
  sorry

/-- The source congruence form of `ω_f`: `ω_f(m)` is the number of `t ∈ {0, …, m - 1}` with
`f(t) ≡ 0 (mod m)`, written with integer divisibility `(m : ℤ) ∣ f(t)`. -/
theorem rootsCountMod_eq_int (f : ℤ[X]) (m : ℕ) :
    rootsCountMod f m =
      ((Finset.range m).filter fun t : ℕ ↦ (m : ℤ) ∣ Polynomial.eval ((t : ℕ) : ℤ) f).card :=
  sorry

end Ch10
