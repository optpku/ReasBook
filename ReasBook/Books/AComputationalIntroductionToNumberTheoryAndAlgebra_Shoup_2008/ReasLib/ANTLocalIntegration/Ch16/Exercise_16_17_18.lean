/-
Authors: Yankun Wang
-/

module
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace ANTLocal.Ch16.Gaussian
abbrev pi : GaussianInt := 1 + Zsqrtd.sqrtd
def congruent (m a b : GaussianInt) : Prop := m ∣ a - b
def basicUnit (e : GaussianInt) : Prop := e = 1 ∨ e = -1 ∨ e = Zsqrtd.sqrtd ∨ e = -Zsqrtd.sqrtd
theorem pi_facts : (2 : GaussianInt) = pi * star pi ∧
    (2 : GaussianInt) = -Zsqrtd.sqrtd * pi ^ 2 ∧ Zsqrtd.norm pi = 2 ∧ Irreducible pi := by sorry
theorem pi_division (a b : ℤ) :
    (pi ∣ (⟨a,b⟩ : GaussianInt) ↔ Even (a - b)) ∧
      (Even (a - b) → (⟨a,b⟩ : GaussianInt) = pi * ⟨(a+b)/2, (b-a)/2⟩) := by sorry
theorem residues (a : GaussianInt) : congruent pi a 0 ∨ congruent pi a 1 := by sorry
theorem quotient : Nonempty ((GaussianInt ⧸ Ideal.span ({pi} : Set GaussianInt)) ≃+* ZMod 2) := by sorry
theorem unique_basicUnit (a : GaussianInt) (ha : congruent pi a 1) :
    ∃! e : GaussianInt, basicUnit e ∧ congruent (2*pi) a e := by sorry
theorem unique_basicUnit_mul (a b : GaussianInt)
    (ha : congruent pi a 1) (hb : congruent pi b 1) :
    ∃! e : GaussianInt, basicUnit e ∧ congruent (2*pi) a (e*b) := by sorry
end ANTLocal.Ch16.Gaussian
