/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Example_17_7_1
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section

open Polynomial
namespace CRTWithErrors

/-- Cancelling the common reconstruction multiplier gives the textbook's decoding chain. -/
theorem ReedSolomonSetup.decode_reconstruction_chain {F : Type*} [Field F]
    [DecidableEq F] (g t r r0 t0 q : F[X])
    (hr : r = g * t) (hr0 : r = r0 * q) (ht0 : t = t0 * q)
    (hq : q ≠ 0) (ht : t ≠ 0) (hdvd : t0 ∣ r0) :
    r0 / t0 = r / t ∧ r / t = (g * t) / t ∧ (g * t) / t = g := by sorry

theorem ReedSolomonSetup.decode_recover_eq_sent {F : Type*} [Field F]
    [DecidableEq F] (g t r r0 t0 q : F[X])
    (hr : r = g * t) (hr0 : r = r0 * q) (ht0 : t = t0 * q)
    (hq : q ≠ 0) (ht : t ≠ 0) (hdvd : t0 ∣ r0) :
    r0 / t0 = g := by
  obtain ⟨h₁, h₂, h₃⟩ := ReedSolomonSetup.decode_reconstruction_chain
    g t r r0 t0 q hr hr0 ht0 hq ht hdvd
  exact h₁.trans (h₂.trans h₃)
end CRTWithErrors
