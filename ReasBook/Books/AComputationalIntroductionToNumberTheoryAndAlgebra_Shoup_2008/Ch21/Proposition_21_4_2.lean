/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Proposition 21.4.2 (book: Appendix A): binomial coefficient identities

Source (Shoup, Appendix A, keyed as Proposition 21.4.2): the boundary identities
`Nat.choose n n = 1` and `Nat.choose n 0 = 1`, and Pascal's identity
`Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k` for `0 < k < n`.

All three are canonical mathlib facts in `Nat.choose`; they are recorded below as typed checks
in the order of the source. The closing sentence (that all binomial coefficients are integers) is
a remark and is not formalized here.
-/

@[expose] public section

/- Proposition 21.4.2 (1): `Nat.choose n n = 1` for every `n : ℕ`. -/
#check (Nat.choose_self : ∀ n : ℕ, Nat.choose n n = 1)

/- Proposition 21.4.2 (2): `Nat.choose n 0 = 1` for every `n : ℕ`. -/
#check (Nat.choose_zero_right : ∀ n : ℕ, Nat.choose n 0 = 1)

/- Proposition 21.4.2 (3): Pascal's identity
`Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k` for `0 < k < n`. -/
#check (Nat.choose_eq_choose_pred_add :
  ∀ {n k : ℕ}, 0 < n → 0 < k →
    Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k)
