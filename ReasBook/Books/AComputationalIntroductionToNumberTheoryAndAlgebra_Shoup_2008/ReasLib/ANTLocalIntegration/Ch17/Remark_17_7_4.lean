/-
Authors: Yankun Wang
-/

module
public import Mathlib.LinearAlgebra.Lagrange
@[expose] public section
open Polynomial
namespace ANTLocal.Ch17.ReedSolomon
noncomputable def nodeProduct {F : Type*} [Field F] {N : ℕ} (x : Fin N → F) : F[X] :=
  ∏ i, (X-C (x i))
noncomputable def interpolate {F : Type*} [Field F] {N : ℕ} (x z : Fin N → F) : F[X] :=
  Lagrange.interpolate Finset.univ x z
noncomputable def errorLocator {F : Type*} [Field F] {N : ℕ}
    (x z : Fin N → F) (g : F[X]) : F[X] := by
  classical
  exact ∏ i ∈ Finset.univ.filter (fun i ↦ g.eval (x i) ≠ z i), (X-C (x i))
theorem node_interpolation_and_error_bridge {F : Type*} [Field F] {N : ℕ}
    (x z : Fin N → F) (hx : Function.Injective x) :
    (nodeProduct x).Monic ∧ (nodeProduct x).natDegree=N ∧
      (interpolate x z).degree < (N:WithBot ℕ) ∧
      (∀ i, (interpolate x z).eval (x i)=z i) ∧
      ∀ g : F[X], nodeProduct x ∣ errorLocator x z g*(g-interpolate x z) := by sorry
end ANTLocal.Ch17.ReedSolomon
