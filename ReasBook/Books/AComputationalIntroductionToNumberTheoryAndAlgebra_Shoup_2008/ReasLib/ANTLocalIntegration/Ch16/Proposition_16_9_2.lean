/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16
/-- PDF page457/book page439 Example16.17 prints a plus sign in the inverse.
It must be a minus: at a=0,b=1 the printed expression has product-1.
The reference PDF/MD remain unchanged; this is the approved mathematical correction. -/
theorem sqrt_two_and_cube_root_two :
    minpoly ℚ (Real.sqrt 2)=X^2-C (2:ℚ) ∧
    minpoly ℚ (Ch16.Exercise_16_10_3.realCbrt 2)=X^3-C (2:ℚ) ∧
    Nonempty (Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) ≃ₐ[ℚ]
      AdjoinRoot (X^2-C (2:ℚ))) ∧
    IsField (Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) ∧
    Module.finrank ℚ (Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ))=2 ∧
    (∀ x : ℝ, x ∈ Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) →
      ∃! ab : ℚ × ℚ, x=(ab.1:ℝ)+(ab.2:ℝ)*Real.sqrt 2) ∧
    (∀ a b : ℚ, a ≠ 0 ∨ b ≠ 0 →
      a^2-2*b^2 ≠ 0 ∧
        ((a:ℝ)+(b:ℝ)*Real.sqrt 2) *
          (((a/(a^2-2*b^2):ℚ):ℝ)-((b/(a^2-2*b^2):ℚ):ℝ)*Real.sqrt 2)=1) ∧
    IsField (Algebra.adjoin ℚ ({Ch16.Exercise_16_10_3.realCbrt 2} : Set ℝ)) ∧
    Module.finrank ℚ (Algebra.adjoin ℚ ({Ch16.Exercise_16_10_3.realCbrt 2} : Set ℝ))=3 ∧
    (∀ x : ℝ, x ∈ Algebra.adjoin ℚ ({Ch16.Exercise_16_10_3.realCbrt 2} : Set ℝ) →
      ∃! abc : ℚ × ℚ × ℚ,
        x=(abc.1:ℝ)+(abc.2.1:ℝ)*Ch16.Exercise_16_10_3.realCbrt 2+
          (abc.2.2:ℝ)*(Ch16.Exercise_16_10_3.realCbrt 2)^2) := by sorry
end ANTLocal.Ch16
