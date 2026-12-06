/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.EuclideanDomain.Basic

/-!
# Remark 3.11.1: Euclid's algorithm for the greatest common divisor

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 92.



See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 92. Lean references include `Ch3.Remark_3_10_3`.






-/

/- Remark 3.11.1: the remark pre-announces Euclid's algorithm for computing greatest common
divisors and asserts no proposition, so it has no new formal owner. The named notion is owned
canonically: `Nat.gcd` (with the Euclidean recursion `Nat.gcd_rec` and the characterizing API
`Nat.gcd_greatest` / `Nat.gcd_dvd_left` / `Nat.gcd_dvd_right`), the book's `ℤ`-valued setting
`Int.gcd` (with `Int.gcd_def`), and the abstract Euclidean-domain owner `EuclideanDomain.gcd`
(with `EuclideanDomain.gcd_dvd_left` and the recursion equation `EuclideanDomain.gcd_eq_gcd_ab`). -/
#check Nat.gcd
#check Nat.gcd_rec
#check Nat.gcd_greatest
#check Nat.gcd_dvd_left
#check Nat.gcd_dvd_right
#check Int.gcd
#check Int.gcd_def
#check EuclideanDomain.gcd
#check EuclideanDomain.gcd_dvd_left
#check EuclideanDomain.gcd_eq_gcd_ab
