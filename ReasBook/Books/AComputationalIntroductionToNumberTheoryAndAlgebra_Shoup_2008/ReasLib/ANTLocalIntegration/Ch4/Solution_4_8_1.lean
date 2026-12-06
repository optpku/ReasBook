/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Congruence.ChineseRemainderErrors

/-!
# Solution 4.8.1 (source §4.6.2, "Chinese remaindering with errors"): the per-coordinate
congruence `a t ≡ b t (mod n i)`

Source passage (Shoup, §4.6.2):

> "We claim that `r ≡ b t (mod n)` (4.22). To show that (4.22) holds, it suffices to show that
> `a t ≡ b t (mod n i)` (4.23) for all `i = 1, …, k`."

The reusable content is owned by
`ReasLib.NumberTheory.Congruence.ChineseRemainderErrors`. The general congruence step, that
`a d ≡ b d (mod m)` follows from `m ∣ d` or from `a c ≡ b c (mod m)` together with `m ∣ c`, lives in
`ReasLib.NumberTheory.Congruence.MulRight`.

This file records the source's (4.23) for a single coordinate over the project carrier
`CRTWithErrorsAlgorithm`: the source's `b i` is `alg.received i`, its modulus `n i` is `alg.n i`, and
`t := ∏ i ∈ B, n i` is `∏ j ∈ B, alg.n j`. Good positions `i ∉ B` use `received i = a % n i`, while bad
positions `i ∈ B` use `n i ∣ t`. The global congruence (4.22) and the decoder correctness are owned by
`CRTWithErrorsAlgorithm.decode_modEq` and `CRTWithErrorsAlgorithm.decode_correct`.
-/

/- Solution 4.8.1 -/
#check (CRTWithErrors.perCoord_modEq_at_mul :
  ∀ {ι : Type _} [Fintype ι] [DecidableEq ι] (alg : CRTWithErrors.CRTWithErrorsAlgorithm ι) {a : ℤ}
    (B : Finset ι), (∀ i, i ∉ B → alg.received i = a % (alg.n i : ℤ)) → ∀ (i : ι),
    (i ∈ B → (alg.n i : ℤ) ∣ ∏ j ∈ B, (alg.n j : ℤ)) →
    Int.ModEq (alg.n i : ℤ) (a * ∏ j ∈ B, (alg.n j : ℤ))
      (alg.received i * ∏ j ∈ B, (alg.n j : ℤ)))

@[expose] public section

namespace CRTWithErrors

/-- Equation (4.23) with the globally reconstructed CRT value b. The bad
coordinates divide the product, and good coordinates have the correct residue. -/
theorem solution_4_8_1_modEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alg : CRTWithErrorsAlgorithm ι) (a : ℤ) (B : Finset ι)
    (henc : ∀ i, i ∉ B → alg.received i = a % (alg.n i : ℤ)) (i : ι) :
    Int.ModEq (alg.n i : ℤ) (a * ∏ j ∈ B, (alg.n j : ℤ))
      ((alg.cnt : ℤ) * ∏ j ∈ B, (alg.n j : ℤ)) :=
  sorry

end CRTWithErrors
