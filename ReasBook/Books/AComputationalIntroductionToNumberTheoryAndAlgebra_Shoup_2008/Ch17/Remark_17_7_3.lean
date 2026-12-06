/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Notation_17_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Example_17_7_1
@[expose] public section

open Polynomial ANTLocal.Ch17.ReedSolomon
namespace PolynomialReconstruction

alias decode_quadratic_time := ANTLocal.Ch17.ReedSolomon.eea_decoder_finite_program

/-- The textbook's three decoding hypotheses also allow the zero polynomial. -/
theorem decode_eq_some_of_atMostErrors {F : Type*} [Field F] [DecidableEq F]
    {k : ℕ} (x : Fin k → F) (hx : Function.Injective x) (m ℓ : ℕ) (g : F[X])
    (D : ReceivedWord x g) (hg : g.degree < (m : WithBot ℕ))
    (herrors : D.corrupted.card ≤ ℓ) (hsize : m + 2 * ℓ ≤ k) :
    decodeViaEEA x D.received hx m ℓ = some g :=
  isErrorCorrectingCode x D.received hx m ℓ hsize g hg
    (D.receivedWithinℓ_of_corrupted_card herrors)

end PolynomialReconstruction
