/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_11_5_Lifting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

/-!
# Exercise 16.11.5 (printed as Exercise 16.22)

Shoup, *A computational introduction to number theory and algebra*, §16.7
(*Formal derivatives*):

> Suppose `p` is a prime, `g ∈ ℤ[X]`, and `x ∈ ℤ`, such that `g(x) ≡ 0 (mod p)` and
> `D(g)(x) ≢ 0 (mod p)`. Show that for every positive integer `e`, there exists an integer
> `x̂` such that `g(x̂) ≡ 0 (mod p ^ e)`, and give an efficient procedure to compute such an
> `x̂`, given `p`, `g`, `x`, and `e`.

The procedure is the lifting chain `HenselLift.henselLiftChain` from the item foundation module:
starting at `x`, each step adds the explicit bounded correction
`p ^ k * correction` at level `p ^ k`. The existential theorem below uses the chain's
`(e - 1)`-th term, whose root invariant is `g(-) ≡ 0 (mod p ^ e)`.

Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

namespace Ch16

open Polynomial

/-- Exercise 16.11.5 (1): a simple root modulo a prime `p` of an integer polynomial `g` lifts to a
root modulo `p ^ e` for every positive integer `e`. -/
theorem exercise_16_11_5 (p e : ℕ) (g : Polynomial ℤ) (x : ℤ) (hp : p.Prime) (he : 1 ≤ e)
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    ∃ xhat : ℤ, Polynomial.eval xhat g ≡ 0 [ZMOD p ^ e] :=
  sorry

/-- Exercise 16.11.5 (2): the efficient procedure computes the witness explicitly as the
`(e - 1)`-th term of the lifting chain `HenselLift.henselLiftChain`, which is a root modulo
`p ^ e`, agrees with `x` modulo `p`; each step adds the bounded correction of
`HenselLift.henselLiftChain_stepForm`. -/
theorem exercise_16_11_5_procedure (p e : ℕ) (g : Polynomial ℤ) (x : ℤ) (hp : p.Prime) (he : 1 ≤ e)
    (hroot : Polynomial.eval x g ≡ 0 [ZMOD p])
    (hderiv : ¬ (p : ℤ) ∣ Polynomial.eval x (Polynomial.derivative g)) :
    Polynomial.eval (HenselLift.henselLiftChain p g x (e - 1)) g ≡ 0 [ZMOD p ^ e] ∧
      HenselLift.henselLiftChain p g x (e - 1) ≡ x [ZMOD p] ∧
        ∀ k : ℕ,
          HenselLift.henselLiftChain p g x (k + 1) =
              HenselLift.henselLiftChain p g x k +
                (p : ℤ) ^ (k + 1) *
                  (HenselLift.correction p (k + 1) g (HenselLift.henselLiftChain p g x k) : ℤ) ∧
            HenselLift.correction p (k + 1) g (HenselLift.henselLiftChain p g x k) < p :=
  sorry


/-- Input coefficients in increasing degree order, with the list length
carried by the actual integer RAM encoding. -/
noncomputable def henselLiftInput (p e : ℕ) (g : Polynomial ℤ) (x : ℤ) : List ℤ :=
  (p : ℤ) :: (e : ℤ) :: x :: List.ofFn (fun i : Fin (g.natDegree + 1) ↦ g.coeff i.val)

/-- The lifting procedure has a uniform finite integer program. Its step
bound is polynomial in the encoded input size and the numerical exponent e,
which permits writing a root of bit length proportional to e. -/
theorem exercise_16_11_5_efficient_lifting :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      ∀ (p e : ℕ) (g : Polynomial ℤ) (x : ℤ), p.Prime → 1 ≤ e →
        g.eval x ≡ 0 [ZMOD p] →
        ¬ (p : ℤ) ∣ g.derivative.eval x →
        let input := henselLiftInput p e g x
        let size := (ANTLocal.IntRAM.serialize input).length
        ANTLocal.IntRAM.ComputesWithin program input
          [HenselLift.henselLiftChain p g x (e - 1)]
          ((C : ℝ) * ((size + e + 1 : ℕ) : ℝ) ^ d) C d := sorry

end Ch16
