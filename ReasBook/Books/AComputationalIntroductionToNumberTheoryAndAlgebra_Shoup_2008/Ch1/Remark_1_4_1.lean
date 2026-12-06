/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Divisors

/-!
# Remark 1.4.1: congruences modulo `n` and residue classes modulo `n`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 33.




The one relation the remark itself names is the link between congruence modulo `n` and residue
classes modulo `n`: a residue class modulo `n` is an element of `ZMod n`, and two integers (or two
naturals) determine the same residue class exactly when they are congruent modulo `n`. That
dictionary is the labeled statement below, in its natural-number and integer forms, as a bridge to
the canonical owners `Nat.ModEq`, `Int.ModEq`, and `ZMod`.

The remaining topics the roadmap lists are pure canonical reuse, so they are recorded as `#check`
anchors for their mathlib owners rather than re-stated:

- Chinese remainder theorem: `ZMod.chineseRemainder` / `Nat.chineseRemainderOfFinset`;
- Euler's phi function: `Nat.totient`;
- Euler's theorem: `Nat.ModEq.pow_totient` / `ZMod.pow_totient`;
- Fermat's little theorem: `ZMod.pow_card` / `ZMod.pow_card_sub_one_eq_one`;
- quadratic residues: `IsSquare` / `legendreSym`;
- summations over divisors: `Nat.divisors` / `Nat.divisorsAntidiagonal`.
-/

/-
Remark 1.4.1: congruence modulo `n` and equality of residue classes modulo `n` are the same
relation. Concretely, on `ℕ` two naturals are congruent modulo `n` exactly when they determine the
same element of the residue-class ring `ZMod n`; on `ℤ` the same holds with the modulus `(n : ℤ)`.
The remark itself asserts nothing beyond this dictionary — the chapter's remaining topics are only
roadmapped — so the dictionary is recorded here as fully typed checks of the canonical mathlib
owners `ZMod.natCast_eq_natCast_iff` and `ZMod.intCast_eq_intCast_iff`.
-/
#check (ZMod.natCast_eq_natCast_iff :
  ∀ (a b c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [MOD c])
#check (ZMod.intCast_eq_intCast_iff :
  ∀ (a b : ℤ) (c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [ZMOD (c : ℤ)])

-- Canonical mathlib owners of the notions this roadmap lists, written with their complete types:
-- the congruence relations and residue classes, the Chinese remainder theorem, Euler's phi
-- function and Euler's theorem, Fermat's little theorem, quadratic residues, and summations over
-- divisors.
#check (Nat.ModEq : ℕ → ℕ → ℕ → Prop)
#check (Int.ModEq : ℤ → ℤ → ℤ → Prop)
#check (ZMod : ℕ → Type)
#check (ZMod.chineseRemainder : ∀ {m n : ℕ}, m.Coprime n → ZMod (m * n) ≃+* ZMod m × ZMod n)
#check (Nat.chineseRemainderOfFinset :
  ∀ {ι : Type} (a s : ι → ℕ) (t : Finset ι),
    (∀ i ∈ t, s i ≠ 0) → (t : Set ι).Pairwise (Function.onFun Nat.Coprime s) →
      {k // ∀ i ∈ t, k ≡ a i [MOD s i]})
#check (Nat.totient : ℕ → ℕ)
#check (Nat.ModEq.pow_totient : ∀ {x n : ℕ}, x.Coprime n → x ^ n.totient ≡ 1 [MOD n])
#check (ZMod.pow_totient : ∀ {n : ℕ} (x : (ZMod n)ˣ), x ^ n.totient = 1)
#check (ZMod.pow_card : ∀ {p : ℕ} [Fact (Nat.Prime p)] (x : ZMod p), x ^ p = x)
#check (ZMod.pow_card_sub_one_eq_one :
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {a : ZMod p}, a ≠ 0 → a ^ (p - 1) = 1)
#check (IsSquare : ∀ {α : Type}, [Mul α] → α → Prop)
#check (legendreSym : ∀ (p : ℕ), [Fact (Nat.Prime p)] → ℤ → ℤ)
#check (Nat.divisors : ℕ → Finset ℕ)
#check (Nat.divisorsAntidiagonal : ℕ → Finset (ℕ × ℕ))
