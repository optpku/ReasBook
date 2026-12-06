/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Example_2_3_4_LinearCongruence
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The solution set of `a * z ≡ b [ZMOD n]` as an arithmetic progression

Foundation module for the counting clause of Example 2.3.4. When `d = Int.gcd a n` divides `b`, the
solutions of `a * z ≡ b [ZMOD n]` inside `{0, …, n - 1}` are exactly the `d` integers

`z₀, z₀ + n', …, z₀ + (d - 1) * n'`,  where `n' = n / d`, `z₀ = t * b' mod n'`, `t = (a')⁻¹ mod n'`.

The owner of the enumerated set is the explicit definition `Int.ModEq.solutionSet` over the positive
modulus `N`, the reduced modulus `n' = N / d`, and the modular-inverse value `z₀` supplied by
`Int.ModEq.coprimeInverseValue`. Its companion API (`mem_solutionSet_iff` and
`solutionSet_eq_progression`) states the membership characterization and the concrete progression
list form of the source. Positivity is carried as the hypothesis `0 < n`; the residue-ring instances
`Int.ModEq.neZero_gcd_toNat` (for `d = Int.gcd a N`) and `Int.ModEq.neZero_div_gcd_toNat` (for the
reduced modulus `N / d`) are named API of the foundation module, so no local instances or notation
are introduced.
-/

public section

namespace Int.ModEq

/-- The base point of the progression of Example 2.3.4 clause (iv): the source's
`z₀ = t b' mod n'` with `t = (a')⁻¹ mod n'`, `a' = a / d`, `b' = b / d`, and `d = Int.gcd a N`,
namely the concrete modular-inverse value `coprimeInverseValue (N / d) (a / d) (b / d)`. The
residue-ring instances for `d` and `N / d` are derived from `[NeZero N]` locally, so they never
appear in the public surface. -/
noncomputable def solutionSetBase (N : ℕ) [NeZero N] (a b : ℤ) : ℤ :=
  -- Local instance justification (proof-local temporary data): `coprimeInverseValue` needs `ZMod` instances.
  letI : NeZero (Int.gcd a N) :=
    ⟨(Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N))).ne'⟩
  letI : NeZero (N / Int.gcd a N) :=
    ⟨(Nat.div_pos (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (NeZero.ne N)))
      (Nat.pos_of_ne_zero (NeZero.ne (Int.gcd a N)))).ne'⟩
  coprimeInverseValue (N / Int.gcd a N) (a / Int.gcd a N) (b / Int.gcd a N)

/-- The `d`-term arithmetic progression of Example 2.3.4 clause (iv): enumerated from the base point
`solutionSetBase N a b` as the image of `{0, …, d - 1}` under `k ↦ z₀ + k * n'`, with
`d = Int.gcd a N` and `n' = (N : ℤ) / d`. This is the source's explicit list
`z₀, z₀ + n', …, z₀ + (d - 1) * n'`. -/
noncomputable def solutionSet (N : ℕ) [NeZero N] (a b : ℤ) : Finset ℤ :=
  (Finset.range (Int.gcd a N)).image
    (fun k : ℕ ↦ solutionSetBase N a b + (k : ℤ) * ((N : ℤ) / (Int.gcd a N)))

/-- `solutionSet` is the source's explicit progression list: for `d = Int.gcd a N` it equals the
image of `{0, …, d - 1}` under `k ↦ z₀ + k * n'` with `z₀ = solutionSetBase N a b` and
`n' = (N : ℤ) / d`. This is the definitional list form `z₀, z₀ + n', …, z₀ + (d - 1) * n'` of
Example 2.3.4 clause (iv). -/
theorem solutionSet_eq_progression (N : ℕ) [NeZero N] (a b : ℤ)
    (hb : (Int.gcd a N : ℤ) ∣ b) :
    solutionSet N a b =
      (Finset.range (Int.gcd a N)).image
        (fun k : ℕ ↦ solutionSetBase N a b + (k : ℤ) * ((N : ℤ) / (Int.gcd a N))) :=
  sorry

/-- Membership characterization of Example 2.3.4 clause (iv): assuming `d = Int.gcd a N` divides
`b`, an integer `z` lies in `solutionSet N a b` if and only if `0 ≤ z`, `z < N`, and
`a * z ≡ b [ZMOD N]`. This bridges the enumerated progression to the source's predicate "the
solutions to the congruence that lie in the interval `{0, …, n - 1}`", using the reduced base point
`z₀ = solutionSetBase N a b`. -/
theorem mem_solutionSet_iff (N : ℕ) [NeZero N] (a b : ℤ)
    (hb : (Int.gcd a N : ℤ) ∣ b) {z : ℤ} :
    z ∈ solutionSet N a b ↔ 0 ≤ z ∧ z < N ∧ a * z ≡ b [ZMOD N] :=
  sorry

/-- In-range placement of the base point of Example 2.3.4 clause (iv): assuming `d = Int.gcd a N`
divides `b`, the concrete value `z₀ = solutionSetBase N a b` satisfies `0 ≤ z₀` and
`z₀ < n'` with `n' = (N : ℤ) / d`, matching the source's `z₀ = t b' mod n'` lying in
`{0, …, n' - 1}`. -/
theorem solutionSetBase_mem_range (N : ℕ) [NeZero N] (a b : ℤ)
    (hb : (Int.gcd a N : ℤ) ∣ b) :
    0 ≤ solutionSetBase N a b ∧ solutionSetBase N a b < (N : ℤ) / (Int.gcd a N) :=
  sorry

/-- Specification of the base point of Example 2.3.4 clause (iv): the concrete value
`z₀ = solutionSetBase N a b` lies in `{0, …, n' - 1}` with `n' = (N : ℤ) / d`, `d = Int.gcd a N`,
and solves the reduced congruence `(a / d) * z₀ ≡ b / d [ZMOD n']`. -/
theorem solutionSetBase_spec (N : ℕ) [NeZero N] (a b : ℤ)
    (hb : (Int.gcd a N : ℤ) ∣ b) :
    0 ≤ solutionSetBase N a b ∧ solutionSetBase N a b < (N : ℤ) / (Int.gcd a N) ∧
      (a / (Int.gcd a N : ℤ)) * solutionSetBase N a b ≡
         b / (Int.gcd a N : ℤ) [ZMOD (N : ℤ) / (Int.gcd a N : ℤ)] :=
  sorry

/-- Set form of the classification of Example 2.3.4 clause (iv): assuming `d = Int.gcd a N`
divides `b`, the in-range solutions of `a * z ≡ b [ZMOD N]` and the integers in
`solutionSet N a b` are the same, i.e. `solutionSet N a b` is exactly the source's
`d`-element progression of solutions in `{0, …, N - 1}`. -/
theorem solutionSet_spec (N : ℕ) [NeZero N] (a b : ℤ)
    (hb : (Int.gcd a N : ℤ) ∣ b) {z : ℤ} :
    (z ∈ solutionSet N a b) ↔ 0 ≤ z ∧ z < (N : ℤ) ∧ a * z ≡ b [ZMOD N] :=
  mem_solutionSet_iff N a b hb

end Int.ModEq
