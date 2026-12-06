/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_4_Subgroups
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_5_1

/-!
# Example 6.2.4: the subgroups `mZ_n` and `Z_n{m}` of `Z_n`

Shoup, Example 6.23 (carried under this item's label `Example 6.2.4`). Let `n > 0` and `m : ℤ`,
and let `d := gcd(m, n)`.

* For a residue class `[z] ∈ Z_n` one has `m[z] = [mz]`, so `[b] ∈ mZ_n` if and only if there is
  `z : ℤ` with `mz ≡ b (mod n)`; by Theorem 2.3.1(i) this is equivalent to `d ∣ b`. Hence `mZ_n`
  consists precisely of the `n/d` classes `[i·d]` for `i = 0, …, n/d - 1`, and `mZ_n = dZ_n`.
* `[z] ∈ Z_n{m}` if and only if `mz ≡ 0 (mod n)`; by Theorem 2.3.1(ii) this is equivalent to
  `z ≡ 0 (mod n/d)`. Hence `Z_n{m}` consists precisely of the `d` classes `[i·(n/d)]` for
  `i = 0, …, d - 1`, and `Z_n{m} = Z_n{d} = (n/d)Z_n`.

Translation. The subgroups `mZ_n` and `Z_n{m}` are the additive owners `Ch6.mZMod n m` and
`Ch6.torsionZMod n m` (the range and kernel of `zsmulAddGroupHom m` on `ZMod n`), defined in
`Ch6.Example_6_2_4_Subgroups`. The reduced modulus `n/d` is the natural number `n / Int.gcd m n`;
the listings are images over the bounded representatives `i < n/d` and `i < d`. The label
`Example 6.2.4 (1)`–`(6)` marks the atomic source clauses; the listing and cardinality results are
companions in the same file.
-/

@[expose] public section

namespace Ch6

/-- Example 6.2.4 (1): for `n > 0`, `m : ℤ`, `d := Int.gcd m n` and `b : ℤ`, the residue class
`[b] ∈ Z_n` lies in `mZ_n` if and only if `d ∣ b`, i.e. if and only if there is `z : ℤ` with
`mz ≡ b (mod n)`. -/
theorem example_6_2_4_mem_mZMod_iff_dvd (n : ℕ) (hn : 0 < n) (m b : ℤ) :
    (b : ZMod n) ∈ mZMod n m ↔ (Int.gcd m n : ℤ) ∣ b :=
  sorry

/-- Example 6.2.4 (2): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the power subgroups
satisfy `mZ_n = dZ_n`. -/
theorem example_6_2_4_mZMod_eq_gcd (n : ℕ) (hn : 0 < n) (m : ℤ) :
    mZMod n m = mZMod n (Int.gcd m n) :=
  sorry

/-- Example 6.2.4 (3): for `n > 0` and `m, b : ℤ`, the residue class `[b] ∈ Z_n` lies in `Z_n{m}`
if and only if `m·b ≡ 0 (mod n)`, the congruence form `mz ≡ 0 (mod n)` of the source with
`z` replaced by the representative `b`. -/
theorem example_6_2_4_mem_torsionZMod_iff_modEq (n : ℕ) (hn : 0 < n) (m b : ℤ) :
    (b : ZMod n) ∈ torsionZMod n m ↔ m * b ≡ 0 [ZMOD n] :=
  sorry

/-- Example 6.2.4 (4): for `n > 0` and `m, b : ℤ` with `d := Int.gcd m n`, the residue class
`[b] ∈ Z_n` lies in `Z_n{m}` if and only if `b ≡ 0 (mod n/d)`, the reduced-modulus consequence
(ii) of Theorem 2.3.1. -/
theorem example_6_2_4_mem_torsionZMod_iff_modEq_reduced (n : ℕ) (hn : 0 < n) (m b : ℤ) :
    (b : ZMod n) ∈ torsionZMod n m ↔ b ≡ 0 [ZMOD (n / Int.gcd m n : ℕ)] :=
  sorry

/-- Example 6.2.4 (5): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the torsion subgroups
satisfy `Z_n{m} = Z_n{d}`. -/
theorem example_6_2_4_torsionZMod_eq_gcd (n : ℕ) (hn : 0 < n) (m : ℤ) :
    torsionZMod n m = torsionZMod n (Int.gcd m n) :=
  sorry

/-- Example 6.2.4 (6): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the torsion subgroup
satisfies `Z_n{m} = (n/d)Z_n`. -/
theorem example_6_2_4_torsionZMod_eq_mZMod (n : ℕ) (hn : 0 < n) (m : ℤ) :
    torsionZMod n m = mZMod n (n / Int.gcd m n) :=
  sorry

/-! ### Companion bridges: listings and cardinalities -/

/-- `mZ_n` consists precisely of the `n/d` distinct residue classes `[i·d]` for
`i = 0, …, n/d - 1`, where `d := Int.gcd m n`. -/
theorem mZMod_eq_gcdMultiples_image (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (mZMod n m : Set (ZMod n)) =
      Set.image (fun i : ℕ ↦ ((i * Int.gcd m n : ℕ) : ZMod n))
        {i : ℕ | i < n / Int.gcd m n} :=
  sorry

/-- `mZ_n` has exactly `n/d` elements, where `d := Int.gcd m n`. -/
theorem mZMod_card (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Nat.card (mZMod n m) = n / Int.gcd m n :=
  sorry

/-- `Z_n{m}` consists precisely of the `d` distinct residue classes `[i·(n/d)]` for
`i = 0, …, d - 1`, where `d := Int.gcd m n`. -/
theorem torsionZMod_eq_gcdMultiples_image (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (torsionZMod n m : Set (ZMod n)) =
      Set.image (fun i : ℕ ↦ ((i * (n / Int.gcd m n) : ℕ) : ZMod n))
        {i : ℕ | i < Int.gcd m n} :=
  sorry

/-- `Z_n{m}` has exactly `d` elements, where `d := Int.gcd m n`. -/
theorem torsionZMod_card (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Nat.card (torsionZMod n m) = Int.gcd m n :=
  sorry

/-- The residue classes `[i·d]` with `i < n/d` are listed by the standard representatives
`Ch2.ZMod.standardClasses (n/d)` multiplied by `d`, for `d := Int.gcd m n`. -/
theorem mZMod_eq_standardClasses_image (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (mZMod n m : Set (ZMod n)) =
      Set.image (fun i : ZMod (n / Int.gcd m n) ↦ ((i.val * Int.gcd m n : ℕ) : ZMod n))
        (Ch2.ZMod.standardClasses (n / Int.gcd m n) : Set (ZMod (n / Int.gcd m n))) :=
  sorry

/-- The residue classes `[i·(n/d)]` with `i < d` are listed by the standard representatives
`Ch2.ZMod.standardClasses d` multiplied by `n/d`, for `d := Int.gcd m n`. -/
theorem torsionZMod_eq_standardClasses_image (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (torsionZMod n m : Set (ZMod n)) =
      Set.image (fun i : ZMod (Int.gcd m n) ↦ ((i.val * (n / Int.gcd m n) : ℕ) : ZMod n))
        (Ch2.ZMod.standardClasses (Int.gcd m n) : Set (ZMod (Int.gcd m n))) :=
  sorry

end Ch6

end
