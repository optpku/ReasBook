/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Algorithm_17_7_1
public import Mathlib.Probability.Distributions.Uniform
@[expose] public section
open Polynomial
namespace ANTLocal.Ch17.RobustSharing
/-- The source encodes the secret in the degree-k coefficient, not the constant. -/
noncomputable def sharingPolynomial {F : Type*} [Field F] (k : ℕ) (secret : F)
    (h : Fin k → F) : F[X] :=
  (∑ i, Polynomial.monomial i.val (h i))+C secret*X^k
noncomputable def shares {F : Type*} [Field F] {k t : ℕ} (secret : F)
    (h : Fin k → F) (x : Fin t → F) : Fin t → F :=
  fun i ↦ (sharingPolynomial k secret h).eval (x i)
theorem privacy {F : Type*} [Field F] [Fintype F] (k t : ℕ) (ht : t ≤ k)
    (x : Fin t → F) (hx : Function.Injective x) (secret : F) :
    (PMF.uniformOfFintype (Fin k → F)).map (fun h ↦ shares secret h x)=
      PMF.uniformOfFintype (Fin t → F) := by sorry
theorem joint_privacy {F U : Type*} [Field F] [Fintype F] (k t : ℕ) (ht : t ≤ k)
    (x : Fin t → F) (hx : Function.Injective x) (encode : U → F) (prior : PMF U) :
    prior.bind (fun u ↦ (PMF.uniformOfFintype (Fin k → F)).map
      (fun h ↦ (shares (encode u) h x,u)))=
      (PMF.uniformOfFintype (Fin t → F)).bind
        (fun view ↦ prior.map (fun u ↦ (view,u))) := by sorry
theorem robust_reconstruction {F U : Type*} [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (encode : U → F) (hinj : Function.Injective encode)
    (x : Fin (3*k+1) → F) (hx : Function.Injective x) (u : U) (h : Fin k → F)
    (received : Fin (3*k+1) → F)
    (herrors : ANTLocal.Ch17.ReedSolomon.distance x received (sharingPolynomial k (encode u) h) ≤ k) :
    ANTLocal.Ch17.ReedSolomon.decodeViaEEA x received hx (k+1) k=
      some (sharingPolynomial k (encode u) h) ∧
      (sharingPolynomial k (encode u) h).coeff k=encode u ∧
      ∀ v : U, encode v=(sharingPolynomial k (encode u) h).coeff k → v=u := by sorry
end ANTLocal.Ch17.RobustSharing
