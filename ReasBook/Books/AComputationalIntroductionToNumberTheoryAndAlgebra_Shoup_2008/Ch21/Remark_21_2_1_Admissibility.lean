/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Step-2 admissibility predicate of Algorithm AKS (Remark 21.2.1 context)

Shoup, Section 21.2 ("The algorithm and its analysis"), step 2 of Algorithm AKS searches for the
smallest integer `r > 1` such that either `gcd(n, r) > 1`, or `gcd(n, r) = 1` and the residue
`[n]_r ∈ Z_r^*` has multiplicative order greater than `4·len(n)^2`. Remark 21.2.1 records how this
search and the associate order computation may be carried out by brute force.

The per-candidate condition on a fixed `r` is the reusable, land-neutral owner `AKS.IsAdmissible`.
The residue `[n]_r ∈ Z_r^*` is realised as `ZMod.unitOfCoprime n h` with `h : n.Coprime r`, exactly
the source's `[n]_r` under `gcd(n, r) = 1`; `len(n)` follows the repository convention
`len a = Nat.size a`. This is the primitive module that the step-2/running-time/correctness items
of Chapter 21 import.
-/

public section

namespace AKS

/-- The step-2 degree bound `4·len(n)^2`, where `len(n)` is `Nat.size n`. -/
def degreeBound (n : ℕ) : ℕ :=
  4 * (Nat.size n) ^ 2

/-- Step-2 admissibility of a candidate value `r` for the integer `n` under test: either
`gcd(n, r) > 1`, or `gcd(n, r) = 1` (i.e. `n.Coprime r`) together with the residue
`[n]_r ∈ Z_r^*` having multiplicative order greater than `4·len(n)^2`.

This is the source's "either `gcd(n, r) > 1` or `gcd(n, r) = 1` and `[n]_r ∈ Z_r^*` has
multiplicative order `> 4 len(n)^2`", the condition bounding the smallest admissible `r` of step 2.
The order branch carries the coprimality witness `h : n.Coprime r` needed to form the unit
`[n]_r = ZMod.unitOfCoprime n h`, so it is stated as `∃ h : n.Coprime r, …`; the value
`len(n)` is `Nat.size n`. -/
def IsAdmissible (n r : ℕ) : Prop :=
  Nat.gcd n r > 1 ∨
    ∃ h : n.Coprime r, degreeBound n < orderOf (ZMod.unitOfCoprime n h)

/-- Unfolding specification of `AKS.IsAdmissible`: the predicate is exactly the disjunction of the
source's gcd branch `gcd(n, r) > 1` and the order branch in which `gcd(n, r) = 1` and
`4·len(n)^2 <` the multiplicative order of `[n]_r`. -/
theorem isAdmissible_iff (n r : ℕ) :
    IsAdmissible n r ↔
      Nat.gcd n r > 1 ∨
        ∃ h : n.Coprime r, degreeBound n < orderOf (ZMod.unitOfCoprime n h) :=
  Iff.rfl

/-- Introduction rule for the gcd branch of `AKS.IsAdmissible`: if `gcd(n, r) > 1` then `r` is
step-2 admissible for `n`. This is the source's branch triggering `return false` in step 4. -/
theorem isAdmissible_of_gcd (n r : ℕ) (h : Nat.gcd n r > 1) : IsAdmissible n r :=
  sorry

/-- Introduction rule for the coprimality/order branch of `AKS.IsAdmissible`: if `gcd(n, r) = 1`
and the residue `[n]_r ∈ Z_r^*` has multiplicative order greater than `4·len(n)^2`, then `r` is
step-2 admissible for `n`. -/
theorem isAdmissible_of_order (n r : ℕ) (hcop : n.Coprime r)
    (hord : degreeBound n < orderOf (ZMod.unitOfCoprime n hcop)) : IsAdmissible n r :=
  sorry

/-- Brute-force `r`-search: if `gcd(n, r) > 1` for some `1 < r`, then `r` has a prime divisor `p`
that also divides `n`. -/
theorem exists_prime_dvd_gcd_of_not_coprime (n r : ℕ) (hr : 1 < r) (h : ¬ n.Coprime r) :
    ∃ p, p ∣ r ∧ p.Prime ∧ p ∣ n :=
  sorry

/-- Step-2 order computation: for `1 < r` and `hcop : n.Coprime r`, the order of the unit
`[n]_r = ZMod.unitOfCoprime n hcop` divides `k` exactly when `n ^ k ≡ 1 [MOD r]`. Computing
successive powers of `n` modulo `r` until reaching `1` therefore determines the order, the least
positive exponent with this property. -/
theorem orderOf_dvd_iff_modEq (n r k : ℕ) (hr : 1 < r) (hcop : n.Coprime r) :
    orderOf (ZMod.unitOfCoprime n hcop) ∣ k ↔ n ^ k ≡ 1 [MOD r] :=
  sorry

end AKS

end
