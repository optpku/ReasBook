/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Sqrt

/-!
# Thue's lemma: reusable existence API

Source (Shoup, Theorem 2.33, §2.8.4 "Square roots of `-1` modulo `p`"): let `n, b, r*, t* ∈ ℤ` with
`0 < r* ≤ n < r* · t*`. Then there exist `r, t ∈ ℤ` with `r ≡ b·t (mod n)`, `|r| < r*`, and
`0 < |t| < t*`.

This module owns the reusable integer existence result together with the explicit witness data used
by later items: the resultant guard `ThueGuard`, the total existence lemma feeding it, and the
optimal resultant `thueOptimum`. The source-facing labeled entry lives in `Ch2/Theorem_2_10_3.lean`,
which imports this module; downstream items (Fermat's two squares, effective Thue) import this
module directly.

Absolute values are carried by `Int.natAbs` casts, since `ℤ` has no absolute value with a `ℤ`
codomain; `r.natAbs < rStar.natAbs` is the faithful reading of `|r| < r*` under the source's
positivity hypotheses. The congruence is written with mathlib's `≡ · [ZMOD ·]` notation for
`Int.ModEq`.
-/

public section

open Int

namespace Int

/-- The resultant guard for Thue's lemma: a natural number `m` is an achievable absolute resultant
`|r|` when there are integers `r, t` with `r ≡ b·t (mod n)`, `r.natAbs = m`, and `0 < |t|`. This is
the predicate minimized by `thueOptimum`; it does not itself bound `|t|`, so the bound `|t| < t*`
is imposed separately by the source-facing statements. -/
def ThueGuard (n b : ℤ) (m : ℕ) : Prop :=
  ∃ r t : ℤ, r.natAbs = m ∧ 0 < t.natAbs ∧ r ≡ b * t [ZMOD n]

/-- Unfolding of `ThueGuard`: the guard holds exactly when some pair `(r, t)` realizes the resultant
`m` with the required congruence and `0 < |t|`. -/
theorem thueGuard_iff (n b : ℤ) (m : ℕ) :
    ThueGuard n b m ↔ ∃ r t : ℤ, r.natAbs = m ∧ 0 < t.natAbs ∧ r ≡ b * t [ZMOD n] :=
  Iff.rfl

/-- Decidability of the resultant guard, supplied classically; `thueOptimum` is therefore
`noncomputable`. -/
noncomputable instance (n b : ℤ) : DecidablePred (ThueGuard n b) :=
  fun _ => Classical.propDecidable _

/-- Totality of the resultant guard: for every `n, b ∈ ℤ` there is an achievable resultant.
The witness is explicit: `t = 1` and `r = b` satisfy `b ≡ b·1 (mod n)`, so `m = b.natAbs` is
an achievable resultant and the search for the minimal resultant is nonempty. Because this
existence proof is constructed rather than deferred, the data definition `thueOptimum` does not
depend on `sorryAx`. -/
theorem exists_thue_resultant_le (n b : ℤ) : ∃ m : ℕ, ThueGuard n b m :=
  ⟨b.natAbs, b, 1, rfl, by decide, by simp [Int.ModEq]⟩

/-- The optimal absolute resultant for the pair `(n, b)`: the least `|r|` achievable by an integer
pair `(r, t)` with `r ≡ b·t (mod n)` and `0 < |t|`. This is the explicit witness constant whose
defining property is `thueOptimum_spec`, with minimality recorded by `thueOptimum_le`. -/
noncomputable def thueOptimum (n b : ℤ) : ℕ :=
  Nat.find (exists_thue_resultant_le n b)

/-- Defining specification of `thueOptimum`: the optimal resultant is achievable, i.e. there are
integers `r, t` with `r.natAbs = thueOptimum n b`, `0 < |t|`, and `r ≡ b·t (mod n)`. -/
theorem thueOptimum_spec (n b : ℤ) : ThueGuard n b (thueOptimum n b) :=
  sorry

/-- Minimality of `thueOptimum`: every achievable resultant `m` is at least the optimal one. -/
theorem thueOptimum_le (n b : ℤ) {m : ℕ} (hm : ThueGuard n b m) : thueOptimum n b ≤ m :=
  sorry

/-- Theorem 2.10.3: Thue's lemma. Let `n, b, r*, t* ∈ ℤ` with `0 < r* ≤ n < r* · t*`. Then there
exist `r, t ∈ ℤ` with `r ≡ b·t (mod n)`, `|r| < r*`, and `0 < |t| < t*`. The pigeonhole proof of the
source counts the `r* · t*` values `i - b·j` for `0 ≤ i < r*`, `0 ≤ j < t*`, two of which are
congruent modulo `n`, and rules out `t = 0` using `|r| < r* ≤ n`. -/
theorem exists_thue (n b rStar tStar : ℤ) (hr : 0 < rStar) (hn : rStar ≤ n)
    (h : n < rStar * tStar) :
    ∃ r t : ℤ, r ≡ b * t [ZMOD n] ∧ r.natAbs < rStar.natAbs ∧ 0 < t.natAbs ∧
      t.natAbs < tStar.natAbs :=
  sorry

end Int

end
