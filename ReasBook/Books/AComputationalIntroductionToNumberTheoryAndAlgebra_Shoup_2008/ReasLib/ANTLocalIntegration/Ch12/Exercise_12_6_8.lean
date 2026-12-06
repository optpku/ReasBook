/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
/-! Exercise 12.6.8 = printed Exercise 12.9, all three parts from pp.353–354.
This is the book's shifted-power algorithm modulo X²−α. The constant
coefficient µ vanishes; the inverse of the linear coefficient ν is the root.
The two excluded values γ²=α are explicitly removed from the trial set. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.AlternativeSquareRoot
open Polynomial ANTLocal.IntRAM ANTLocal.RandomIntRAM

def B {p : ℕ} (α γ : ZMod p) : Prop :=
  IsUnit (γ^2-α) ∧ IsSquare (γ^2-α)
noncomputable def g {p : ℕ} (β : ZMod p) : (ZMod p)[X] :=
  (X-C β)^((p-1)/2) - (X+C β)^((p-1)/2)
noncomputable def remainder {p : ℕ} [Fact p.Prime] (α γ : ZMod p) : (ZMod p)[X] :=
  (C γ-X)^((p-1)/2) %ₘ (X^2-C α)

theorem B_roots (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (β : (ZMod p)ˣ) (γ : ZMod p) :
    B ((β : ZMod p)^2) γ ↔ (g (β : ZMod p)).eval γ = 0 := by sorry

theorem remainder_formula (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (α γ : ZMod p) (hα : IsUnit α) (hs : IsSquare α)
    (hγ : ¬ B α γ) (hγ' : γ^2 ≠ α) :
    (remainder α γ).coeff 0 = 0 ∧
      (remainder α γ).coeff 1 ≠ 0 ∧
      ((remainder α γ).coeff 1)⁻¹ ^ 2 = α ∧
      remainder α γ = C ((remainder α γ).coeff 1) * X := by sorry

theorem square_root_algorithm :
    ∃ code : RandomIntRAM.Program, ∃ C storeC storeD : ℕ, 0 < C ∧
      ∀ p : ℕ, ∀ hp : p.Prime, p ≠ 2 →
        letI : Fact p.Prime := ⟨hp⟩
        ∀ α : ZMod p, IsUnit α → IsSquare α →
          ExpectedWithin code [(p:ℤ),(α.val:ℤ)]
            (fun out => ∃ γ : ZMod p, ¬ B α γ ∧ γ^2 ≠ α ∧
              out = [((((remainder α γ).coeff 1)⁻¹).val : ℤ)])
            (C * (bitLength (p:ℤ) : ℝ≥0∞)^3) storeC storeD := by sorry
end ANTLocal.Ch12.AlternativeSquareRoot
