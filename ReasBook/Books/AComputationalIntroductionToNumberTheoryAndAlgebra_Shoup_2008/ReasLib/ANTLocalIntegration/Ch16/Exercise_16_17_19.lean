/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_15
@[expose] public section
namespace ANTLocal.Ch16.Gaussian
noncomputable def piOrder (a : GaussianInt) : ℕ := by
  classical
  exact if a=0 then 0 else Nat.findGreatest (fun e ↦ pi^e ∣ a) (Zsqrtd.norm a).toNat
noncomputable def trimPi (a : GaussianInt) : GaussianInt := a/(pi^piOrder a)
noncomputable def adjustment (a b : GaussianInt) : GaussianInt := by
  classical
  exact ([1,-1,Zsqrtd.sqrtd,-Zsqrtd.sqrtd].find?
    (fun e ↦ congruent (2*pi) b (e*a))).getD 1
noncomputable def preparedPair (p : GaussianInt × GaussianInt) : GaussianInt × GaussianInt :=
  let a := trimPi p.1
  let b := trimPi p.2
  if magnitude b < magnitude a then (b,a) else (a,b)
noncomputable def subtractPair (p : GaussianInt × GaussianInt) : GaussianInt × GaussianInt :=
  (p.1,p.2-adjustment p.1 p.2*p.1)
noncomputable def binaryIteration (p : GaussianInt × GaussianInt) : GaussianInt × GaussianInt :=
  if p.2=0 then p else subtractPair (preparedPair p)
noncomputable def commonPiOrder (a b : GaussianInt) : ℕ := min (piOrder a) (piOrder b)
noncomputable def initialPair (a b : GaussianInt) : GaussianInt × GaussianInt :=
  (a/(pi^commonPiOrder a b),b/(pi^commonPiOrder a b))
noncomputable def binaryTrace (a b : GaussianInt) : ℕ → GaussianInt × GaussianInt
  | 0 => initialPair a b
  | t+1 => binaryIteration (binaryTrace a b t)
noncomputable def binaryResult (a b : GaussianInt) (t : ℕ) : GaussianInt :=
  pi^commonPiOrder a b*(binaryTrace a b t).1
theorem gaussian_pi_ary_gcd_algorithm :
    ∃ (code : ANTLocal.IntRAM.Program) (C D : ℕ), 0 < C ∧
      ∀ a b : GaussianInt, a ≠ 0 → b ≠ 0 → ∃ t : ℕ,
        (binaryTrace a b t).2=0 ∧ IsGCD a b (binaryResult a b t) ∧
        ANTLocal.IntRAM.ComputesWithin code (pairInput a b) (integerOutput (binaryResult a b t))
          (C*(max (inputLength a) (inputLength b))^2) C D := by sorry
end ANTLocal.Ch16.Gaussian
