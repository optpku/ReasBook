/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Congruence.MulRight

/-!
# Per-coordinate congruence for Chinese remaindering with errors

For a decoder assembled from pairwise coprime moduli `n i`, received residues `received i`, a
message `a`, and a set `B` of bad positions, the product `t := ∏ j ∈ B, n j` satisfies
`a t ≡ received i · t (mod n i)` at every coordinate `i`. Good positions `i ∉ B` give this from
`received i = a % n i`, while bad positions give it because `n i` divides `t`.
-/

public section

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Per-coordinate version of the congruence `a t ≡ b t (mod n i)`, where `t := ∏ j ∈ B, n j` and
`b := received`. At a good position, where `received i = a % n i`, the congruence holds by the
division algorithm; at a bad position, where `n i` divides the whole product `t`, both sides are
multiples of `n i`. -/
theorem perCoord_modEq_at_mul (alg : CRTWithErrorsAlgorithm ι) {a : ℤ} (B : Finset ι)
    (henc : ∀ i, i ∉ B → alg.received i = a % (alg.n i : ℤ)) (i : ι)
    (hbad : i ∈ B → (alg.n i : ℤ) ∣ ∏ j ∈ B, (alg.n j : ℤ)) :
    Int.ModEq (alg.n i : ℤ) (a * ∏ j ∈ B, (alg.n j : ℤ))
      (alg.received i * ∏ j ∈ B, (alg.n j : ℤ)) :=
  sorry

end CRTWithErrors
