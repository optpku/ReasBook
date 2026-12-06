/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Theorem 7.4.4: remainder and root factor for a ring

Shoup, §7.2.3 "Polynomial evaluation" (source Theorem 7.12):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 198.



This is the *linear* division-with-remainder specialization of the bivariate remainder theorem: for
`g ∈ R[X]` and `x : R`, dividing `g` by the monic polynomial `X - x` leaves the constant remainder
`g(x) = Polynomial.eval x g`. Mathlib owns the whole computation:

* `Polynomial.modByMonic` and `Polynomial.divByMonic` give the quotient and remainder of division by
  a monic polynomial, related by the shipped remainder decomposition
  `Polynomial.modByMonic_add_div : p %ₘ q + q * (p /ₘ q) = p`;
* `Polynomial.modByMonic_X_sub_C_eq_C_eval : p %ₘ (X - C a) = C (p.eval a)` identifies the
  remainder with the constant `g(x)`;
* `Polynomial.unique` (equivalently `Polynomial.div_modByMonic_unique`) supplies the source's
  uniqueness clause whenever the divisor is monic;
* `Polynomial.X_sub_C_dvd_sub_C_eval : X - C a ∣ p - C (p.eval a)` and its divisibility form are
  the first statement;
* `Polynomial.dvd_iff_isRoot : X - C a ∣ p ↔ IsRoot p a` (with `IsRoot p a` unfolding to
  `p.eval a = 0`) is exactly the source's "in particular" clause.

Following the decision ladder, the source-faithful decomposition, the uniqueness clause, and the
root-factor equivalence are recorded as atomic labeled companions over these shipped owners; the
`In particular` clause is split off into its own declaration. All theorem bodies are `:= sorry`:
this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Theorem 7.4.4 (1). Let `R` be a ring, `g ∈ R[X]`, and `x ∈ R`. Then there exists a polynomial
`q ∈ R[X]` with `g = (X - x) q + g(x)`: take `q := g /ₘ (X - C x)`, and the quotient law
`Polynomial.modByMonic_add_div` recombined with the remainder identity
`Polynomial.modByMonic_X_sub_C_eq_C_eval` gives the decomposition. -/
theorem theorem_7_4_4_exists {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    ∃ q : Polynomial R,
      g = (Polynomial.X - Polynomial.C x) * q + Polynomial.C (Polynomial.eval x g) :=
  by
    refine ⟨g /ₘ (Polynomial.X - Polynomial.C x), ?_⟩
    rw [add_comm, ← Polynomial.modByMonic_X_sub_C_eq_C_eval g x]
    exact (Polynomial.modByMonic_add_div g (Polynomial.X - Polynomial.C x)).symm

/-- Theorem 7.4.4 (2). Uniqueness of the quotient of clause (1): if `g = (X - x) q + g(x)` for some
`q ∈ R[X]`, then `q` is the canonical quotient `g /ₘ (X - C x)`. This is the source's "a unique
polynomial `q`", obtained from `Polynomial.div_modByMonic_unique` (via `Polynomial.unique`) applied
to the monic divisor `X - C x`. -/
theorem theorem_7_4_4_unique {R : Type u} [CommRing R] (g : Polynomial R) (x : R)
    (q : Polynomial R)
    (hq : g = (Polynomial.X - Polynomial.C x) * q + Polynomial.C (Polynomial.eval x g)) :
    q = g /ₘ (Polynomial.X - Polynomial.C x) :=
  by
    rcases subsingleton_or_nontrivial R with h | h
    · letI := h
      exact Subsingleton.elim _ _
    · letI := h
      have hd : (Polynomial.C (g.eval x)).degree < (Polynomial.X - Polynomial.C x).degree := by
        rw [Polynomial.degree_X_sub_C]
        exact Polynomial.degree_C_le.trans_lt (by decide : (0 : WithBot ℕ) < 1)
      exact (Polynomial.div_modByMonic_unique q _ (Polynomial.monic_X_sub_C x)
        ⟨by simpa only [add_comm] using hq.symm, hd⟩).1.symm

/-- Theorem 7.4.4 (3). The "in particular" clause: `x` is a root of `g` (i.e. `g(x) = 0`, encoded
as `Polynomial.IsRoot g x`) if and only if `(X - x)` divides `g`. This is mathlib's
`Polynomial.dvd_iff_isRoot` together with the definitional unfolding
`g.IsRoot x ↔ Polynomial.eval x g = 0`. -/
theorem theorem_7_4_4_dvd_iff_isRoot {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    (Polynomial.X - Polynomial.C x) ∣ g ↔ g.IsRoot x :=
  by
    apply Polynomial.dvd_iff_isRoot

end Ch7

end

/- Main labeled entry for this item: Shoup Theorem 7.12 (§7.2.3 Polynomial evaluation), recorded
under the item label `Theorem 7.4.4`. For any ring `R`, `g ∈ R[X]`, and `x ∈ R`, there is a unique
`q ∈ R[X]` with `g = (X - x) q + g(x)`, and `x` is a root of `g` iff `(X - x) ∣ g`. The
source-facing clauses `Ch7.theorem_7_4_4_exists`, `Ch7.theorem_7_4_4_unique`, and
`Ch7.theorem_7_4_4_dvd_iff_isRoot` above reuse the shipped mathlib owners
`Polynomial.modByMonic`, `Polynomial.divByMonic`, `Polynomial.modByMonic_add_div`,
`Polynomial.modByMonic_X_sub_C_eq_C_eval`, `Polynomial.X_sub_C_dvd_sub_C_eval`,
`Polynomial.div_modByMonic_unique`, `Polynomial.dvd_iff_isRoot`, and `Polynomial.IsRoot`, checked
below. -/
#check @Polynomial.divByMonic
#check @Polynomial.modByMonic
#check @Polynomial.modByMonic_add_div
#check @Polynomial.modByMonic_X_sub_C_eq_C_eval
#check @Polynomial.X_sub_C_dvd_sub_C_eval
#check @Polynomial.div_modByMonic_unique
#check @Polynomial.dvd_iff_isRoot
#check @Polynomial.IsRoot
#check @Ch7.theorem_7_4_4_exists
#check @Ch7.theorem_7_4_4_unique
#check @Ch7.theorem_7_4_4_dvd_iff_isRoot
