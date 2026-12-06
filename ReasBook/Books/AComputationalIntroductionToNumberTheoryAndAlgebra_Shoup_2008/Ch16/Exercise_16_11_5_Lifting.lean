/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic

/-!
# Prime-power lifting of a simple root of an integer polynomial

Shoup, *A computational introduction to number theory and algebra*, §16.7, Exercise 16.22
(item `Exercise 16.11.5`): a simple root modulo the prime `p` of a polynomial
`g ∈ ℤ[X]` lifts to a root modulo every `p ^ e`.

This module owns the concrete correction `correction` and the integer lifting sequence
`henselLiftChain`. The source-facing theorems remain in `Ch16.Exercise_16_11_5`; this module
must never import it.

Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

namespace Ch16.HenselLift

open Polynomial

/-- The correction prescription at level `k` for the simple root `x`: `c` lies in `[0, p)` and
`x + p ^ k * c` is a root of `g` modulo `p ^ (k + 1)`. -/
def IsCorrection (p k : ℕ) (g : Polynomial ℤ) (x : ℤ) (c : ℕ) : Prop :=
  c < p ∧ Polynomial.eval (x + (p : ℤ) ^ k * (c : ℤ)) g ≡ 0 [ZMOD p ^ (k + 1)]

/-- Existence of a bounded correction: if `g(x) ≡ 0 (mod p ^ k)` and `D(g)(x)` is not divisible
by `p`, some `c < p` makes `x + p ^ k * c` a root modulo `p ^ (k + 1)`. -/
theorem exists_isCorrection {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p ^ k])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    ∃ c : ℕ, IsCorrection p k g x c :=
  sorry

/-- Solve the linear congruence for the correction using one extended gcd.
The level is positive in the root-correctness specification, so higher Taylor
terms vanish modulo the next prime power. -/
noncomputable def correction (p : ℕ) (k : ℕ) (g : Polynomial ℤ) (x : ℤ) : ℕ :=
  let rhs := -(g.eval x) / (p : ℤ) ^ k
  let inverse := Int.gcdA (g.derivative.eval x) (p : ℤ)
  (rhs * inverse % (p : ℤ)).toNat

/-- Boundedness of the correction: `correction p k g x < p`. -/
theorem correction_lt {p k : ℕ} (hp : p.Prime) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p ^ k])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    correction p k g x < p :=
  sorry

/-- Defining congruence of the correction: `x + p ^ k * correction` is a root of `g` modulo
`p ^ (k + 1)`. -/
theorem correction_root {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p ^ k])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    Polynomial.eval (x + (p : ℤ) ^ k * (correction p k g x : ℤ)) g ≡ 0 [ZMOD p ^ (k + 1)] :=
  sorry

/-- Specification bundle of the correction: it lies in `[0, p)` and the corrected point is a
root modulo `p ^ (k + 1)`. -/
theorem correction_spec {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p ^ k])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    IsCorrection p k g x (correction p k g x) :=
  ⟨correction_lt hp g hroot hderiv, correction_root hp hk g hroot hderiv⟩

/-- The one-step lifting map: the source's `x̂ = x + p ^ k * c` at level `k`. -/
noncomputable def liftStep (p k : ℕ) (g : Polynomial ℤ) (x : ℤ) : ℤ :=
  x + (p : ℤ) ^ k * (correction p k g x : ℤ)

/-- One-step correctness: `g(liftStep p k g x) ≡ 0 (mod p ^ (k + 1))`. -/
theorem liftStep_root {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p ^ k])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    Polynomial.eval (liftStep p k g x) g ≡ 0 [ZMOD p ^ (k + 1)] :=
  sorry

/-- Nondivisibility of the derivative is preserved by a lifting step, so the procedure can be
iterated to the next level. -/
theorem liftStep_deriv {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p ^ k])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    ¬ (p : ℤ) ∣ Polynomial.eval (liftStep p k g x) (Polynomial.derivative g) :=
  sorry

/-- The lifted root agrees with the previous root modulo `p ^ k`. -/
theorem liftStep_agrees {p k : ℕ} (hp : p.Prime) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p ^ k])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    liftStep p k g x ≡ x [ZMOD p ^ k] :=
  sorry

/-- The lifting sequence starting at the simple root `x`: the `e`-th term is obtained from the
previous term by the one-step correction at level `e + 1`, so it is a root modulo
`p ^ (e + 1)`. Its root and derivative invariants are recorded by
`henselLiftChain_root` and `henselLiftChain_deriv`. -/
noncomputable def henselLiftChain (p : ℕ) (g : Polynomial ℤ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | e + 1 => liftStep p (e + 1) g (henselLiftChain p g x e)

/-- The procedure starts at the supplied root. -/
theorem henselLiftChain_zero (p : ℕ) (g : Polynomial ℤ) (x : ℤ) :
    henselLiftChain p g x 0 = x :=
  rfl

/-- The recursive step of the procedure: `henselLiftChain p g x (e + 1)` is the level-`e + 1`
lifting step applied to `henselLiftChain p g x e`. -/
theorem henselLiftChain_succ (p e : ℕ) (g : Polynomial ℤ) (x : ℤ) :
    henselLiftChain p g x (e + 1) = liftStep p (e + 1) g (henselLiftChain p g x e) :=
  rfl

/-- Step form of the procedure at level `k`: the `(k + 1)`-th term is the previous term plus
the concrete correction `p ^ (k + 1) * c`, with `c = correction p (k + 1) g x_k` bounded by
`p`; this exposes the iterated lifting computation. -/
theorem henselLiftChain_stepForm (p k : ℕ) (g : Polynomial ℤ) (x : ℤ) (hp : p.Prime) :
    henselLiftChain p g x (k + 1) =
        henselLiftChain p g x k +
          (p : ℤ) ^ (k + 1) *
            (correction p (k + 1) g (henselLiftChain p g x k) : ℤ) ∧
      correction p (k + 1) g (henselLiftChain p g x k) < p :=
  ⟨rfl, sorry⟩

/-- Root invariant of the procedure: the `e`-th term is a root of `g` modulo `p ^ (e + 1)`. -/
theorem henselLiftChain_root {p e : ℕ} (hp : p.Prime) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    Polynomial.eval (henselLiftChain p g x e) g ≡ 0 [ZMOD p ^ (e + 1)] :=
  sorry

/-- Derivative invariant of the procedure: every term is still a simple root modulo `p`. -/
theorem henselLiftChain_deriv {p e : ℕ} (hp : p.Prime) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    ¬ (p : ℤ) ∣
      Polynomial.eval (henselLiftChain p g x e) (Polynomial.derivative g) :=
  sorry

/-- Compatibility of the procedure: the term at level `e + 1` agrees with the previous term
modulo `p ^ (e + 1)`. -/
theorem henselLiftChain_agrees {p e : ℕ} (hp : p.Prime) (g : Polynomial ℤ) {x : ℤ}
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    henselLiftChain p g x (e + 1) ≡ henselLiftChain p g x e [ZMOD p ^ (e + 1)] :=
  sorry

end Ch16.HenselLift
