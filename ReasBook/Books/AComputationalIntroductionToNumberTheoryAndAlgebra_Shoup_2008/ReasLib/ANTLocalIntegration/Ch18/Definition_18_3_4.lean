/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Pi
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
noncomputable def boundedPolynomial {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) : F[X] :=
  ∑ i, Polynomial.monomial i.val (a i)
noncomputable def gcdFamily {F : Type*} [Field F] [DecidableEq F]
    (start : F[X]) (polys : List F[X]) : F[X] := polys.foldl EuclideanDomain.gcd start
noncomputable def lambdaDegree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m s : ℕ) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin s → Fin m → F ↦
    IsUnit (gcdFamily 0 (List.ofFn fun i ↦ boundedPolynomial (a i))))).card : ℚ) /
      (Fintype.card F)^(m*s)
noncomputable def lambdaPhi {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (phi : F[X]) (s : ℕ) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin s → Fin phi.natDegree → F ↦
    IsUnit (gcdFamily phi (List.ofFn fun i ↦ boundedPolynomial (a i))))).card : ℚ) /
      (Fintype.card F)^(phi.natDegree*s)
theorem lambdaPhi_ge_lambdaDegree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (phi : F[X]) (s : ℕ) : lambdaDegree (F := F) phi.natDegree s ≤ lambdaPhi phi s := by sorry
end ANTLocal.Ch18
