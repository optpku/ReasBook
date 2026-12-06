/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_4_Subgroups
public import Mathlib.Data.ZMod.Basic

/-!
# Example 6.2.5: the subgroups `mZ_n` and `Z_n{m}` via the gcd `d = gcd(m, n)`

Shoup, Example 6.2.5. Let `n > 0` and `m : ℤ`, and let `d := Int.gcd m n`.

* `mZ_n` consists precisely of the `n/d` distinct residue classes `[i·d]` with
  `i = 0, …, n/d - 1`; in particular `mZ_n = dZ_n`.
* `[z] ∈ Z_n{m}` if and only if `mz ≡ 0 (mod n)`, equivalently `z ≡ 0 (mod n/d)`;
  thus `Z_n{m}` consists precisely of the `d` distinct residue classes `[i·(n/d)]` with
  `i = 0, …, d - 1`, and in particular `Z_n{m} = Z_n{d} = (n/d)Z_n`.

Translation. The subgroups are the bundled additive subgroups `Ch6.mZMod n m` and
`Ch6.torsionZMod n m` (range and kernel of `zsmulAddGroupHom m` on `ZMod n`), defined in
`Ch6.Example_6_2_4_Subgroups`. The reduced modulus `n/d` is `n / Int.gcd m n`. Each listing is
an image over the bounded representatives `i < n/d` or `i < d`, and the distinctness of the
displayed residue classes is the separate `Set.InjOn` statement. The atomic clauses are tagged
`Example 6.2.5 (1)`–`(5)`.
-/

@[expose] public section

namespace Ch6

/-- Example 6.2.5 (1): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the power subgroup
`mZ_n` consists precisely of the residue classes `[i·d]` for `i < n/d`. -/
theorem example_6_2_5_mZMod_eq_listing (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (mZMod n m : Set (ZMod n)) =
      Set.image (fun i : ℕ ↦ ((i * Int.gcd m n : ℕ) : ZMod n))
        {i : ℕ | i < n / Int.gcd m n} :=
  sorry

/-- Example 6.2.5 (1): the residue classes `[i·d]` for `i < n/d` are pairwise distinct, where
`d := Int.gcd m n`. -/
theorem example_6_2_5_mZMod_eq_listing_injOn (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Set.InjOn (fun i : ℕ ↦ ((i * Int.gcd m n : ℕ) : ZMod n))
      {i : ℕ | i < n / Int.gcd m n} :=
  sorry

/-- Example 6.2.5 (1): the subgroup `mZ_n` has exactly the `n/d` residue classes listed above,
where `d := Int.gcd m n`. -/
theorem example_6_2_5_mZMod_card (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Nat.card (mZMod n m) = n / Int.gcd m n :=
  sorry

/-- Example 6.2.5 (1): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the power subgroups
satisfy `mZ_n = dZ_n`. -/
theorem example_6_2_5_mZMod_eq_gcd (n : ℕ) (hn : 0 < n) (m : ℤ) :
    mZMod n m = mZMod n (Int.gcd m n) :=
  sorry

/-- Example 6.2.5 (2): for `n > 0` and `m, b : ℤ`, the residue class `[b] ∈ Z_n` lies in
`Z_n{m}` if and only if `m·b ≡ 0 (mod n)`, the congruence form `mz ≡ 0 (mod n)` with the
representative `b` of `[z]`. -/
theorem example_6_2_5_mem_torsionZMod_iff_modEq (n : ℕ) (hn : 0 < n) (m b : ℤ) :
    (b : ZMod n) ∈ torsionZMod n m ↔ m * b ≡ 0 [ZMOD n] :=
  sorry

/-- Example 6.2.5 (3): for `n > 0` and `m, b : ℤ` with `d := Int.gcd m n`, the residue class
`[b] ∈ Z_n` lies in `Z_n{m}` if and only if `b ≡ 0 (mod n/d)`. -/
theorem example_6_2_5_mem_torsionZMod_iff_modEq_reduced (n : ℕ) (hn : 0 < n) (m b : ℤ) :
    (b : ZMod n) ∈ torsionZMod n m ↔ b ≡ 0 [ZMOD (n / Int.gcd m n : ℕ)] :=
  sorry

/-- Example 6.2.5 (4): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the torsion subgroup
`Z_n{m}` consists precisely of the residue classes `[i·(n/d)]` for `i < d`. -/
theorem example_6_2_5_torsionZMod_eq_listing (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (torsionZMod n m : Set (ZMod n)) =
      Set.image (fun i : ℕ ↦ ((i * (n / Int.gcd m n) : ℕ) : ZMod n))
        {i : ℕ | i < Int.gcd m n} :=
  sorry

/-- Example 6.2.5 (4): the residue classes `[i·(n/d)]` for `i < d` are pairwise distinct,
where `d := Int.gcd m n`. -/
theorem example_6_2_5_torsionZMod_eq_listing_injOn (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Set.InjOn (fun i : ℕ ↦ ((i * (n / Int.gcd m n) : ℕ) : ZMod n))
      {i : ℕ | i < Int.gcd m n} :=
  sorry

/-- Example 6.2.5 (4): the subgroup `Z_n{m}` has exactly the `d` residue classes listed above,
where `d := Int.gcd m n`. -/
theorem example_6_2_5_torsionZMod_card (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Nat.card (torsionZMod n m) = Int.gcd m n :=
  sorry

/-- Example 6.2.5 (5): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the torsion subgroups
satisfy `Z_n{m} = Z_n{d}`. -/
theorem example_6_2_5_torsionZMod_eq_gcd (n : ℕ) (hn : 0 < n) (m : ℤ) :
    torsionZMod n m = torsionZMod n (Int.gcd m n) :=
  sorry

/-- Example 6.2.5 (5): for `n > 0` and `m : ℤ` with `d := Int.gcd m n`, the torsion subgroup
satisfies `Z_n{m} = (n/d)Z_n`. -/
theorem example_6_2_5_torsionZMod_eq_mZMod (n : ℕ) (hn : 0 < n) (m : ℤ) :
    torsionZMod n m = mZMod n (n / Int.gcd m n) :=
  sorry

end Ch6
