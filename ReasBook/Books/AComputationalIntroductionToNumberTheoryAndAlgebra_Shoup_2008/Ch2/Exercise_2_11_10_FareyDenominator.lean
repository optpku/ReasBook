/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval

/-!
# Exercise 2.11.10: fractions with bounded denominators and reduced denominators

For a positive integer `n` the source sets

* `F n := { i / n ∈ ℚ : i = 0, …, n - 1 }`, and
* `G d := { a / d ∈ ℚ : a ∈ ℤ, gcd (a, d) = 1 }` for each positive integer `d`,

and then asks how `F n` is partitioned by the sets `G d` over the divisors `d ∣ n`, and how these
pieces are counted by the Euler totient `φ`.

This module owns the concrete data and its membership API:

* `Shoup.intervalFractions n = F n` and `Shoup.reducedFractions d = G d`, as `Finset ℚ`;
* the membership lemmas `Shoup.mem_intervalFractions` and `Shoup.mem_reducedFractions`, which
  recover the source's set-builder descriptions;
* `Shoup.integerNumerators d = { a ∈ ℤ : 0 ≤ a < d, gcd (a, d) = 1 }`, the numerator set in the
  source's definition of `G d`, with `Shoup.mem_integerNumerators`;
* `Shoup.intervalPiece d = { a / d : a = 0, …, d - 1, gcd (a, d) = 1 }`, the second set of
  source clause (b), with `Shoup.mem_intervalPiece`, and the identification
  `Shoup.intervalPiece_eq_inter` that this explicit piece is `F n ∩ G d` for `d ∣ n`.

Each element of `F n` is represented by the fraction `i / n` with `0 ≤ i < n`, so the numerator
canonicalization `Nat.divisorOfFraction` (the denominator of `q` in lowest terms) is the natural
owner of the "unique positive divisor" appearing in source clause (a).
-/

public section

namespace Shoup

/-- `F n := { i / n ∈ ℚ : i = 0, …, n - 1 }`, the set of fractions with denominator `n` in
`[0, 1)`. -/
def intervalFractions (n : ℕ) : Finset ℚ :=
  Finset.image (fun i : ℕ ↦ ((i : ℚ) / (n : ℚ) : ℚ)) (Finset.range n)

/-- `G d := { a / d ∈ ℚ : a ∈ ℤ, gcd (a, d) = 1 }`, the set of fractions whose denominator `d` is
in lowest terms. Since `a / d = (a mod d) / d`, the numerators are taken in
`Finset.Ico (-(d : ℤ)) (d : ℤ)`, which covers every residue class modulo `d`. -/
def reducedFractions (d : ℕ) : Finset ℚ :=
  Finset.image (fun a : ℤ ↦ ((a : ℚ) / (d : ℚ) : ℚ))
    ((Finset.Ico (-(d : ℤ)) (d : ℤ)).filter (fun a ↦ a.natAbs.Coprime d))

/-- A rational `q` lies in `F n` exactly when `q = i / n` for some `i ∈ {0, …, n - 1}`. -/
theorem mem_intervalFractions {n : ℕ} {q : ℚ} :
    q ∈ intervalFractions n ↔ ∃ i : ℕ, i < n ∧ q = (i : ℚ) / (n : ℚ) := sorry

/-- A rational `q` lies in `G d` exactly when `q = a / d` for some integer `a` coprime to `d`. -/
theorem mem_reducedFractions {d : ℕ} {q : ℚ} :
    q ∈ reducedFractions d ↔ ∃ a : ℤ, a.natAbs.Coprime d ∧ q = (a : ℚ) / (d : ℚ) := sorry

/-- The numerator set `{ a ∈ ℤ : 0 ≤ a < d, gcd (a, d) = 1 }` appearing both in the definition of
`G d` and in source clause (b); for `0 < d` it is a complete set of representatives of the reduced
residues modulo `d`. -/
def integerNumerators (d : ℕ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) (d : ℤ)).filter fun a ↦ a.natAbs.Coprime d

/-- An integer `a` lies in `Shoup.integerNumerators d` exactly when `0 ≤ a < d` and `a` is coprime
to `d`. -/
theorem mem_integerNumerators {d : ℕ} {a : ℤ} :
    a ∈ integerNumerators d ↔ 0 ≤ a ∧ a < (d : ℤ) ∧ a.natAbs.Coprime d := sorry

/-- The set `{ a / d : a = 0, …, d - 1, gcd (a, d) = 1 }` of source clause (b). -/
def intervalPiece (d : ℕ) : Finset ℚ :=
  Finset.image (fun a : ℤ ↦ ((a : ℚ) / (d : ℚ) : ℚ)) (integerNumerators d)

/-- A rational `q` lies in `Shoup.intervalPiece d` exactly when `q = a / d` for some integer `a`
with `0 ≤ a < d` and `a` coprime to `d`. -/
theorem mem_intervalPiece {d : ℕ} {q : ℚ} :
    q ∈ intervalPiece d ↔ ∃ a : ℤ, 0 ≤ a ∧ a < (d : ℤ) ∧ a.natAbs.Coprime d ∧
      q = (a : ℚ) / (d : ℚ) := sorry

/-- The explicit piece `{ a / d : a = 0, …, d - 1, gcd (a, d) = 1 }` of source clause (b) is the
intersection `F n ∩ G d` whenever `d` is a positive divisor of `n`. -/
theorem intervalPiece_eq_inter {n d : ℕ} (hd : 0 < d) (hdvd : d ∣ n) :
    intervalPiece d = intervalFractions n ∩ reducedFractions d := sorry

/-- The piece `{ a / d : a = 0, …, d - 1, gcd (a, d) = 1 }` has exactly `d.totient` elements. -/
theorem intervalPiece_card {d : ℕ} (hd : 0 < d) : (intervalPiece d).card = d.totient := sorry

/-- The set `F n` is partitioned into the pieces `F n ∩ G d` over the positive divisors `d` of
`n`. -/
theorem biUnion_intervalPiece_eq_intervalFractions {n : ℕ} (hn : 0 < n) :
    (n.divisors.biUnion fun d ↦ intervalPiece d) = intervalFractions n := sorry

/-- The pieces `F n ∩ G d` of the partition of `F n` indexed by the positive divisors `d` of `n`
are pairwise disjoint. -/
theorem disjoint_intervalPiece {n d e : ℕ} (hd : 0 < d) (he : 0 < e) (hde : d ≠ e) :
    Disjoint (intervalPiece d) (intervalPiece e) := sorry

end Shoup

end
