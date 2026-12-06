/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient

/-!
# Factoring from a nonzero multiple of `φ(n)` (for Remark 4.10.3)

Source (Shoup, §4.7 "The RSA cryptosystem", Remark 4.10.3): "if one could compute the decryption
exponent `d`, then `e * d - 1` would be a multiple of `φ(n)`, and as we shall see later in §10.4,
given any multiple of `φ(n)`, we can easily factor `n`."

This module owns the two primitive, repeatedly importable objects behind that remark:

* `Nat.NontrivialFactor n`, the bundled data of a *nontrivial* factorisation witness of `n`: a
  divisor `g` with `1 < g < n`. It is genuine data in `Type` (the concrete divisor produced by a
  factoring algorithm), not a bare existential, and it is the object later §10.4 factoring items
  construct and consume.
* `Nat.nontrivialFactor_of_dvd_totient_multiple`, the §10.4 reduction itself: any nonzero multiple
  `m` of `φ(n)` exposes a nontrivial factor of `n`. Its statement is recorded here; its proof is
  §10.4 material and is deferred.
-/

public section

namespace Nat

/-- A nontrivial factor of `n`: a divisor `g` of `n` which is neither `1` nor `n` itself. This is
the bundled data owner for the source's "we can factor `n`", carrying the concrete divisor produced
by the §10.4 factoring procedure rather than hiding it behind an existential. -/
structure NontrivialFactor (n : ℕ) where
  /-- The divisor of `n` exhibited by the factorisation. -/
  g : ℕ
  /-- The exhibited value divides `n`. -/
  dvd : g ∣ n
  /-- The exhibited value is not the trivial factor `1`. -/
  one_lt : 1 < g
  /-- The exhibited value is a proper factor, hence not `n` itself. -/
  lt : g < n

/-- Constructor for `Nat.NontrivialFactor` from a raw divisor together with its proper bounds;
this is the source-facing way to build the bundled factor data. -/
def NontrivialFactor.of_dvd_bounds {n g : ℕ} (hdvd : g ∣ n) (h1 : 1 < g) (hlt : g < n) :
    NontrivialFactor n :=
  ⟨g, hdvd, h1, hlt⟩

/-- Membership/specification bridge for `Nat.NontrivialFactor`: a value `g` is the distinguished
divisor of some bundled nontrivial factor of `n` exactly when `g ∣ n` and `1 < g < n`, so
downstream users can move between the bundled structure and the raw predicate. -/
theorem NontrivialFactor.mem_iff {n g : ℕ} :
    (∃ h : NontrivialFactor n, h.g = g) ↔ g ∣ n ∧ 1 < g ∧ g < n :=
  sorry

/-- Given any nonzero multiple `m` of `φ(n)`, one can factor `n`: there is a nontrivial divisor
`g` of `n`. This is the §10.4 reduction invoked by the source ("given any multiple of `φ(n)`, we
can easily factor `n`"), stated at the natural abstraction of an arbitrary nonzero multiple so
that later §10.4 factoring items can build on it directly. The bundled form of the witness is the
companion `Nat.nontrivialFactor_of_dvd_totient_multiple'`. -/
theorem nontrivialFactor_of_dvd_totient_multiple {n m : ℕ}
    (hN : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) (hm : m ≠ 0) (hdvd : n.totient ∣ m) :
    ∃ g, g ∣ n ∧ 1 < g ∧ g < n :=
  sorry

/-- Bundled companion of `Nat.nontrivialFactor_of_dvd_totient_multiple`: a nonzero multiple `m` of
`φ(n)` yields a concrete `Nat.NontrivialFactor n`, i.e. the exhibited divisor together with its
divisibility and proper bounds, so downstream §10.4 algorithms can consume the factor as data. -/
theorem nontrivialFactor_of_dvd_totient_multiple' {n m : ℕ}
    (hN : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) (hm : m ≠ 0)
    (hdvd : n.totient ∣ m) : Nonempty (NontrivialFactor n) :=
  sorry

end Nat
