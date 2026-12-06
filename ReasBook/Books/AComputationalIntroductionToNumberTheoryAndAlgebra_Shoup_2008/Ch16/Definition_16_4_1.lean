/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Definition 16.4.1: polynomial evaluation at an element of an algebra

*A computational introduction to number theory and algebra*, §16.4 (*Polynomial evaluation*).

Let `E` be an `R`-algebra, `g = Σᵢ aᵢ Xⁱ ∈ R[X]`, and `α ∈ E`.

> `g(α) := Σᵢ aᵢ αⁱ`.
>
> `α` is a root of `g` if `g(α) = 0_E`.

In Lean, `g(α)` is `Polynomial.aeval α g` (canonically `Polynomial.eval₂ (algebraMap R E) α g`),
`g(α) = 0_E` is `Polynomial.aeval α g = 0`, and the root criterion is recorded as
`Polynomial.IsRoot.def`. The bundled evaluation map `ρ`, its image `R[α]`, and minimality
are owned by Definition 16.4.2. The source formula and root criterion are canonical mathlib
notions, recorded below by `Polynomial.eval₂_eq_sum` and a labeled `#check` block.
-/

/- Definition 16.4.1: given an `R`-algebra `E`, a polynomial `g ∈ R[X]` and `α ∈ E`, the
evaluation `g(α) = Σᵢ aᵢ αⁱ` is `Polynomial.aeval α g = g.eval₂ (algebraMap R E) α`; it is the
image of `g` under the bundled algebra homomorphism `Polynomial.aeval α : R[X] →ₐ[R] E`, whose
underlying ring homomorphism is `Polynomial.eval₂RingHom (algebraMap R E) α : R[X] →+* E`; `α` is a
root of `g` precisely when `Polynomial.aeval α g = 0`. -/
#check (Polynomial.aeval : ∀ {R E : Type} [CommSemiring R] [Semiring E] [Algebra R E],
  E → Polynomial R →ₐ[R] E)
#check (fun {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (x : S) =>
  (Polynomial.eval₂RingHom f x : Polynomial R →+* S))
#check @Polynomial.eval₂_eq_sum
#check @Polynomial.aeval_X
#check @Polynomial.IsRoot.def
