/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
public import Mathlib.Data.ZMod.Units

/-!
# Exercise 21.2.2: brute-force computation of `r` and of the order of `[n]_r` in `Z_r^*`

Shoup, Section 21.2:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 567.



The step-2 condition is the admissibility predicate `AKS.IsAdmissible` owned by
`Ch21.Remark_21_2_1_Admissibility`; brute-force search over `r = 2, 3, …` finds its least witness
whenever a witness exists. The residue `[n]_r` is the unit `ZMod.unitOfCoprime n h` of `(ZMod r)ˣ`
for `h : n.Coprime r`; the finite unit group makes the brute-force loop of powers
`[n]_r ^ 1, [n]_r ^ 2, …` terminate, and its count is the multiplicative order
`orderOf (ZMod.unitOfCoprime n h)`.
-/

public section

open AKS

/-- The successive powers of `[n]_r` in the finite group `(ZMod r)ˣ` reach the identity, since
the group is finite; this makes the brute-force scan of powers `[n]_r ^ 1, [n]_r ^ 2, …` terminate.
-/
theorem unitOfCoprime_pow_card_eq_one {n r : ℕ} (h : n.Coprime r) :
    (ZMod.unitOfCoprime n h) ^ Nat.card (ZMod r)ˣ = 1 :=
  pow_card_eq_one'

/-- The successive powers of `[n]_r` in the finite group `(ZMod r)ˣ` include the identity, so
`Nat.find` of the least positive exponent is well defined. -/
theorem unitOfCoprime_exists_pos_pow_eq_one {n r : ℕ} (h : n.Coprime r) :
    ∃ k, 0 < k ∧ (ZMod.unitOfCoprime n h) ^ k = 1 :=
  ⟨Nat.card (ZMod r)ˣ, Nat.card_pos, unitOfCoprime_pow_card_eq_one h⟩

/-- Exercise 21.2.2 (1): after verifying that `gcd(n, r) = 1`, brute-force determination of the
multiplicative order of `[n]_r ∈ Z_r^*` by computing successive powers of `n` modulo `r`: the
multiplicative order `orderOf (ZMod.unitOfCoprime n h)` is precisely the least `k > 0` whose power
`[n]_r ^ k` is the identity, i.e. the unique `k > 0` with `[n]_r ^ k = 1` and no positive smaller
exponent `m < k` satisfying `[n]_r ^ m = 1`. -/
theorem orderOf_unitOfCoprime_eq_iff_isLeast_power {n r : ℕ} (h : n.Coprime r) (k : ℕ)
    (hk : 0 < k) :
    orderOf (ZMod.unitOfCoprime n h) = k ↔
      (ZMod.unitOfCoprime n h) ^ k = 1 ∧
        ∀ m, m < k → 0 < m → (ZMod.unitOfCoprime n h) ^ m ≠ 1 :=
  sorry

/-- The least positive exponent reached by the brute-force scan of powers is the multiplicative
order of `[n]_r`, matching the minimality characterization
`orderOf_unitOfCoprime_eq_iff_isLeast_power`. -/
theorem orderOf_unitOfCoprime_eq_find_pos_pow_eq_one {n r : ℕ} (h : n.Coprime r) :
    orderOf (ZMod.unitOfCoprime n h) = Nat.find (unitOfCoprime_exists_pos_pow_eq_one h) :=
  sorry

/-- Exercise 21.2.2 (2): the search for `r` in step 2 can be done by brute-force search: if step 2
of Algorithm AKS has some admissible value `r > 1` for the integer `n`, then enumerating
`r = 2, 3, …` finds a least admissible `r > 1`, i.e. an explicit witness together with the failure
of every smaller candidate. -/
theorem exists_isAdmissible_bruteForce (n : ℕ) (h : ∃ r, 1 < r ∧ IsAdmissible n r) :
    ∃ r, 1 < r ∧ IsAdmissible n r ∧ ∀ r', 1 < r' → r' < r → ¬ IsAdmissible n r' :=
  sorry

end
