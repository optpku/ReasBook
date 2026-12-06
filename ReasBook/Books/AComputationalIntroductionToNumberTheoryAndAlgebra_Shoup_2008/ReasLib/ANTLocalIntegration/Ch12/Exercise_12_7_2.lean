/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_7_1
/-! The Jacobi kernel is an equal mixture of its square and nonsquare
cosets. Consequently the distinguishing gap from squares is halved. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.QRDistinguisher
open ANTLocal.RootReductions
theorem equal_mixture_gap (n : ℕ) (hn : Blum n) (f : (ZMod n)ˣ → ℝ≥0∞)
    (hf : ∀ a, f a ≤ 1) :
    |(average (fun a : JacobiKernel n => f a.val)).toReal -
        (average (fun a : SquareUnits n => f a.val)).toReal| =
      distinguishingGap n f / 2 := by sorry
end ANTLocal.Ch12.QRDistinguisher
