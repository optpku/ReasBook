/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Remark 2.4.1: systems of linear congruences with relatively prime moduli

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 40.



The remark introduces no new object and asserts no independent proposition of its own: the theorem
it names is stated separately as Theorem 2.4.1 (`Ch2/Theorem_2_4_1.lean`; that file imports this
one, so it is not imported or `#check`ed here). Its mathematical contribution is the *setup* — a
system of congruences `x ≡ a i [MOD s i]` whose moduli `s` are "relatively prime in pairs" — and the
canonical owners of the announced result are `Nat.chineseRemainderOfFinset`,
`Nat.chineseRemainderOfFinset_lt_prod` (product modulus `∏ i ∈ t, s i`), the two-modulus form
`Nat.chineseRemainder` with its uniqueness `Nat.chineseRemainder_modEq_unique`, and the residue-ring
equivalence `ZMod.chineseRemainder`.

For a family `s : ι → ℕ` the source's "relatively prime in pairs" is exactly the canonical condition
`Set.Pairwise t (Function.onFun Nat.Coprime s)`; the labeled block below checks those canonical
owners. No new declaration is introduced.
-/

public section

/-
Remark 2.4.1

The source introduces systems of linear congruences among moduli that are relatively prime in
pairs and announces the Chinese remainder theorem. The canonical owners of that result and of
the pairwise-coprimality condition are the following Mathlib declarations.
-/
#check (Nat.chineseRemainderOfFinset :
  ∀ {ι : Type} (a s : ι → ℕ) (t : Finset ι), (∀ i ∈ t, s i ≠ 0) →
    (t : Set ι).Pairwise (Function.onFun Nat.Coprime s) →
      { k : ℕ // ∀ i ∈ t, k ≡ a i [MOD s i] })

/- The Chinese remainder solution modulo `∏ i ∈ t, s i` is less than that product. -/
#check (fun {ι : Type} (a s : ι → ℕ) (t : Finset ι) (hs : ∀ i ∈ t, s i ≠ 0)
    (pp : (t : Set ι).Pairwise (Function.onFun Nat.Coprime s)) =>
  (Nat.chineseRemainderOfFinset_lt_prod a s hs pp :
    (Nat.chineseRemainderOfFinset a s t hs pp : ℕ) < ∏ i ∈ t, s i))

/- For coprime `n` and `m`, the canonical Chinese remainder solution is congruent to `a` modulo
`n` and to `b` modulo `m`. -/
#check (Nat.chineseRemainder :
  ∀ {m n : ℕ}, n.Coprime m → ∀ a b : ℕ,
    { k : ℕ // k ≡ a [MOD n] ∧ k ≡ b [MOD m] })

/- The Chinese remainder solution is unique modulo the product `n * m`. -/
#check (Nat.chineseRemainder_modEq_unique :
  ∀ {m n : ℕ} (co : n.Coprime m) {a b z : ℕ}, z ≡ a [MOD n] → z ≡ b [MOD m] →
    z ≡ (Nat.chineseRemainder co a b : ℕ) [MOD n * m])

/- Congruence modulo coprime `m` and `n` is equivalent to congruence modulo their product. -/
#check (Nat.modEq_and_modEq_iff_modEq_mul :
  ∀ {a b m n : ℕ}, m.Coprime n →
    (a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD m * n]))

/- The Chinese remainder isomorphism from `ZMod (m * n)` to the product of `ZMod m` and
`ZMod n`. -/
#check (ZMod.chineseRemainder :
  ∀ {m n : ℕ}, m.Coprime n → (ZMod (m * n)) ≃+* (ZMod m × ZMod n))

end
