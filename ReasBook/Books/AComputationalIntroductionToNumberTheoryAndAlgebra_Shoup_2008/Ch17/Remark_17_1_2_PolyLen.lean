/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Degree.Defs

open Polynomial

/-!
# Shoup's polynomial length `len` (source §17.1, used throughout Chapter 17)

Shoup's *A Computational Introduction to Number Theory and Algebra* measures polynomial size
throughout §17.1 by the coefficient-vector length

> `len(g) = deg(g) + 1` for `g ≠ 0`, and `len(g) = 1` for `g = 0`.

This is the size parameter of every §17.1 cost claim, including the residue-ring arithmetic of
Remark 17.1.2 (`O(len(f))` for add/sub and `O(len(f)^2)` for multiplication in `R[X]/(f)`).

The owner here is `polyLen`, a plain `ℕ`-valued function on `R[X]` over any semiring `R`. It is
deliberately *not* `Nat.size`: the chapter's `len` for *integers* is the bit length `Nat.size`
(`Ch4.Remark_4_10_1`), whereas the `len` of a *polynomial* is its coefficient-vector length, which
is not `Nat.size` in general (e.g. `polyLen (C 3) = 1` but `Nat.size 3 = 2`). The companion
`polyLen_eq_coeffList_length_add_one` relates `polyLen` to mathlib's `Polynomial.coeffList`, whose
length differs from Shoup's `len` only in the zero case (`coeffList 0 = []`, so its length is `0`
rather than `1`).
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [Semiring R] [DecidableEq R]

/-- Shoup's polynomial length `len(g)`: the coefficient-vector length of `g ∈ R[X]`, equal to
`deg(g) + 1` for `g ≠ 0` and to `1` for `g = 0`. This is the size parameter `len(f)` of the §17.1
residue-ring arithmetic costs. -/
noncomputable def polyLen (g : R[X]) : ℕ :=
  if g = 0 then 1 else g.natDegree + 1

/-- Unfolding companion for `polyLen`: the `len` of a polynomial is determined by the
two source cases, `len(g) = 1` when `g = 0` and `len(g) = deg(g) + 1` otherwise. -/
theorem polyLen_def (g : R[X]) (h : g = 0) : polyLen g = 1 :=
  sorry

/-- Unfolding companion for `polyLen` in the nonzero case, complementary to `polyLen_def`. -/
theorem polyLen_def_of_ne (g : R[X]) (h : g ≠ 0) : polyLen g = g.natDegree + 1 :=
  sorry

/-- Defining equation for the zero case: `len(0) = 1`, the source's explicit convention for the
zero polynomial. -/
theorem polyLen_zero : polyLen (0 : R[X]) = 1 :=
  sorry

/-- Defining equation for the nonzero case: for `g ≠ 0`, `len(g) = deg(g) + 1`, the source's
`deg(g) + 1` clause. -/
theorem polyLen_eq_natDegree_add_one (g : R[X]) (hg : g ≠ 0) : polyLen g = g.natDegree + 1 :=
  sorry

/-- `len` is always positive: the §17.1 size parameter of a polynomial is a positive natural number,
so it can be used as the argument of a running-time function. -/
theorem polyLen_pos (g : R[X]) : 0 < polyLen g :=
  sorry

/-- Bridge to mathlib's coefficient list: for `g ≠ 0`, Shoup's `len(g)` is the length of
`Polynomial.coeffList g`. (The two notions differ only at `g = 0`, where Shoup's `len(0) = 1` while
`(coeffList 0).length = 0`.) -/
theorem polyLen_eq_coeffList_length (g : R[X]) (hg : g ≠ 0) : polyLen g = g.coeffList.length :=
  sorry

end PolyQuotient

end
