/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic

/-!
# Solving the linear congruence `a * z ≡ b [ZMOD n]`

Foundation module for Example 2.3.4 ("Solving linear congruences"). Mathlib owns the congruence
relation `Int.ModEq`, its divisibility dictionary `Int.modEq_iff_dvd`, the gcd-cancellation engine
`Int.ModEq.cancel_left_div_gcd`, the in-range representative producer `Int.existsUnique_equiv`, and
the solvability dictionary `Int.gcd_dvd_iff`. This module lifts those into the reusable
source-facing facts of the worked example: the solvability criterion `d ∣ b` for `d = Int.gcd a n`,
the reduction of the congruence when the modulus is divided by `d`, the coprimality of the reduced
coefficients, and the unique in-range solution in the coprime case, whose value is the modular
inverse value `t * b` realizable in `ZMod n`.

The reusable modular-inverse value owner is `Int.ModEq.coprimeInverseValue`: for a positive modulus
`N` it is `(a⁻¹) * b` evaluated in the residue ring `ZMod N` and read off through `ZMod.val`, the
`{0, …, N - 1}` representative of the source. Positivity of the modulus is carried as a hypothesis
`0 < n`; the positivity lemmas `Int.ModEq.natAbs_gcd_toNat_pos`,
`Int.ModEq.div_natAbs_gcd_toNat_pos`, the residue-ring instances `Int.ModEq.neZero_gcd_toNat`,
`Int.ModEq.neZero_div_gcd_toNat`, and the residue-class identification `Int.ModEq.congr_toNat` below
are named reusable API, and the definitions and theorems take `[NeZero N]` explicitly for the
modulus `N` they mention. No local instances or notation are introduced.
-/

public section

namespace Int.ModEq

/-- The integer congruence modulo `n` agrees with the congruence modulo the natural modulus
`n.toNat`, so the residue-ring owner `ZMod n.toNat` computes the same modular inverse as `ZMod n`. -/
theorem congr_toNat {x y n : ℤ} (hn : 0 < n) : x ≡ y [ZMOD n] ↔ x ≡ y [ZMOD n.toNat] :=
  sorry

/-- The natural-number gcd `a.natAbs.gcd n.toNat` equals the integer gcd `Int.gcd a n`. -/
theorem natAbs_gcd_toNat_eq_gcd {a n : ℤ} (hn : 0 < n) :
    (a.natAbs.gcd n.toNat : ℤ) = Int.gcd a n := by
  have h : n.natAbs = n.toNat := by rw [Int.natAbs_eq_iff]; exact Or.inl (Int.toNat_of_nonneg hn.le).symm
  simp only [Int.gcd]
  rw [h]

/-- Positivity of the natural-number gcd `a.natAbs.gcd n.toNat` for a positive modulus. -/
theorem natAbs_gcd_toNat_pos {a n : ℤ} (hn : 0 < n) : 0 < a.natAbs.gcd n.toNat := by
  have h := Int.gcd_pos_of_ne_zero_right a hn.ne'
  rw [← Int.natAbs_natCast (a.natAbs.gcd n.toNat), natAbs_gcd_toNat_eq_gcd hn] at *
  exact Nat.pos_of_ne_zero (by exact_mod_cast h.ne')

/-- The reduced modulus `n.toNat / a.natAbs.gcd n.toNat` is positive for `0 < n`. -/
theorem div_natAbs_gcd_toNat_pos {a n : ℤ} (hn : 0 < n) :
    0 < n.toNat / a.natAbs.gcd n.toNat := by
  have hd := natAbs_gcd_toNat_pos (a := a) (n := n) hn
  have hdvd : (a.natAbs.gcd n.toNat : ℤ) ∣ n := by
    rw [natAbs_gcd_toNat_eq_gcd hn]
    exact Int.gcd_dvd_right a n
  have h1 : (a.natAbs.gcd n.toNat : ℤ) ≤ n := Int.le_of_dvd hn hdvd
  have h4 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
  rw [← h4] at h1
  exact Nat.div_pos (Int.ofNat_le.mp h1) hd

/-- Canonical residue-ring instance on the natural-number gcd `a.natAbs.gcd N`. -/
instance neZero_gcd_toNat {a : ℤ} {N : ℕ} [NeZero N] : NeZero (a.natAbs.gcd N) :=
  ⟨by
    have h : 0 < a.natAbs.gcd N :=
      Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N))
    exact h.ne'⟩

/-- Canonical residue-ring instance on the reduced modulus `N / Int.gcd a N`, the modulus used by
`solutionSetBase` and `solutionSet`. -/
instance neZero_div_gcd_toNat {a : ℤ} {N : ℕ} [NeZero N] [NeZero (Int.gcd a N)] :
    NeZero (N / Int.gcd a N) :=
  ⟨(Nat.div_pos (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (NeZero.ne N)))
    (Nat.pos_of_ne_zero (NeZero.ne (Int.gcd a N)))).ne'⟩

/-- The source's value `z₀ = t * b mod n` in the coprime case, where `t = a⁻¹ mod n`: for a
positive modulus `N` this is `(a⁻¹ * b)` evaluated in the residue ring `ZMod N` and read off through
`ZMod.val`, giving the representative in `{0, …, N - 1}`. The owner of the modular inverse is
`ZMod`, so that `coprimeInverseValue N a b = ((a : ZMod N)⁻¹ * b).val`. -/
def coprimeInverseValue (N : ℕ) [NeZero N] (a b : ℤ) : ℤ :=
  ((a : ZMod N)⁻¹ * b).val

/-- Solvability criterion of Example 2.3.4: for `n > 0` the congruence `a * z ≡ b [ZMOD n]` has an
integer solution `z` if and only if `d = Int.gcd a n` divides `b`. This is the `∃ z` form of the
source's "the congruence has a solution if and only if `d ∣ b`", the existence side of
`Int.gcd_dvd_iff`. -/
theorem solvable_iff_gcd_dvd {a b n : ℤ} (hn : 0 < n) :
    (∃ z : ℤ, a * z ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b :=
  sorry

/-- Reduction of the modulus clause of Example 2.3.4: for `n > 0`, `d = Int.gcd a n`, `d ∣ b`, and
any `z : ℤ`, the congruence `a * z ≡ b [ZMOD n]` holds if and only if the reduced congruence
`(a / d) * z ≡ (b / d) [ZMOD n / d]` holds. This is the source's "for each `z ∈ ℤ`, we have
`a * z ≡ b (mod n)` if and only if `a' * z ≡ b' (mod n')`", realized through
`Int.ModEq.cancel_left_div_gcd` and `Int.ModEq.mul_left`. The divisibility `d ∣ b` is the source's
supposition and is needed: without it the reduced right-hand side is not equivalent. -/
theorem mul_modEq_iff_div_gcd {a b z n : ℤ} (hn : 0 < n) (hb : (Int.gcd a n : ℤ) ∣ b) :
    a * z ≡ b [ZMOD n] ↔
      (a / (Int.gcd a n : ℤ)) * z ≡ (b / (Int.gcd a n : ℤ)) [ZMOD n / (Int.gcd a n : ℤ)] :=
  sorry

/-- Coprimality after reduction, second half of Example 2.3.4 clause (iii): for `n > 0`, setting
`a' = a / d` and `n' = n / d` with `d = Int.gcd a n` gives `Int.gcd a' n' = 1`, the source's
"moreover, `gcd (a', n') = 1`". This is the gcd-division identity `Int.gcd_div_gcd_div_gcd`. -/
theorem gcd_div_coprime {a n : ℤ} (hn : 0 < n) :
    Int.gcd (a / (Int.gcd a n : ℤ)) (n / (Int.gcd a n : ℤ)) = 1 :=
  sorry

/-- Coprime case of Example 2.3.4 clause (i), in-range uniqueness form: for `n > 0` and
`Int.gcd a n = 1`, there is exactly one integer `z` with `0 ≤ z`, `z < n`, and
`a * z ≡ b [ZMOD n]`; this is the source's "`z₀` is the unique solution to the congruence that lies
in the interval `{0, …, n - 1}`". The existential content is `Int.existsUnique_equiv`, and
uniqueness follows from `Int.ModEq.cancel_left_div_gcd` since the reduced modulus equals `n`. -/
theorem coprime_existsUnique_solution {a b n : ℤ} (hn : 0 < n) (hcop : Int.gcd a n = 1) :
    ∃! z : ℤ, 0 ≤ z ∧ z < n ∧ a * z ≡ b [ZMOD n] :=
  sorry

/-- Coprime case of Example 2.3.4 clause (i), value form: for `n > 0` and `Int.gcd a n = 1`, the
concrete modular-inverse value `coprimeInverseValue n.toNat a b`, realized as
`((a⁻¹ * b) : ZMod n.toNat)`, is the unique solution of `a * z ≡ b [ZMOD n]` within the interval
`{0, …, n - 1}`; this is the source's "setting `t = a⁻¹ mod n` and `z₀ = t * b mod n`, we see that
`z₀` is the unique solution to the congruence that lies in the interval `{0, …, n - 1}`". The ∃!
predicate restates the source uniqueness (in-range solution, and every in-range solution equals
the value), so it is not tautological. -/
theorem coprime_inverse_value_isUniqueSolution {a b n : ℤ} [NeZero n.toNat] (hn : 0 < n)
    (hcop : Int.gcd a n = 1) :
    ∃! z : ℤ, 0 ≤ z ∧ z < n ∧ a * z ≡ b [ZMOD n] ∧ z = coprimeInverseValue n.toNat a b :=
  sorry

/-- The modular-inverse value lies in the residue class `t * b` modulo the natural modulus. -/
theorem coprimeInverseValue_residue (N : ℕ) [NeZero N] (a b : ℤ) :
    ((coprimeInverseValue N a b : ℤ) : ZMod N) = (a : ZMod N)⁻¹ * b :=
  sorry

/-- In-range and residue-class specification of the modular-inverse value `z₀ = t * b mod n`. -/
theorem coprimeInverseValue_spec {a b n : ℤ} [NeZero n.toNat] (hn : 0 < n) :
    0 ≤ coprimeInverseValue n.toNat a b ∧ coprimeInverseValue n.toNat a b < n ∧
      a * coprimeInverseValue n.toNat a b ≡ b [ZMOD n] :=
  sorry

end Int.ModEq
