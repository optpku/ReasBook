/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineKernelLaw
import Mathlib.Tactic

/-! The two products used by the final gcd can be computed with ordinary
modular multiplication.  Moving both unit denominators across the gcd
does not change the output or either of the two refusal cases. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AntStatements.Ch15.SEFParityRows

def leftProduct {n y : ℕ} [NeZero n] (d : (ZMod n)ˣ) (r : Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ)
    (J : Finset (Fin ((sourceSEFFactorBase y).card+2))) :=
  (∏ i ∈ J,r i) * d^(J.card/2)

def rightProduct {n y : ℕ} [NeZero n] (valid : SourceSEFValid n y) (d : (ZMod n)ˣ)
    (r : Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) (J : Finset (Fin ((sourceSEFFactorBase y).card+2))) :=
  ∏ j : Fin (sourceSEFFactorBase y).card, (sourceSEFPrimeUnit n y valid j) ^
    ((∑ i ∈ J, ((r i ^ 2*d:(ZMod n)ˣ):ZMod n).val.factorization (sourceSEFPrimeAt y j))/2)

theorem relationGamma_products {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) (d : (ZMod n)ˣ)
    (r : Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) :
    let J := relationSupport d (fun i => r i^2)
    relationGamma hv d r = leftProduct d r J / rightProduct hv d r J := by
  dsimp only
  let J:=relationSupport d (fun i=>r i^2)
  have half : (J.card:ℤ)/2=((J.card/2:ℕ):ℤ) := rfl
  have sums (j : Fin (sourceSEFFactorBase y).card) :
      (∑ i ∈ J, sourceSEFExponents n y d (r i ^ 2) j)/2 =
        (((∑ i ∈ J, ((r i ^ 2*d:(ZMod n)ˣ):ZMod n).val.factorization (sourceSEFPrimeAt y j))/2:ℕ):ℤ) := by
    simp [sourceSEFExponents,Int.natCast_ediv]
  change (∏ i ∈ J,r i)/sourceSEFBeta n y _ hv d (fun i=>r i^2) J=leftProduct d r J / rightProduct hv d r J
  simp only [sourceSEFBeta,half,sums,zpow_neg,zpow_natCast,leftProduct,rightProduct]
  simp [div_eq_mul_inv,mul_comm,mul_assoc]

def productOutput {n : ℕ} [NeZero n] (L R : (ZMod n)ˣ) : ℤ :=
  if L=R ∨ L = -R then -1 else (Nat.gcd (((L:ZMod n)-(R:ZMod n)).val) n : ℤ)

theorem productOutput_eq {n : ℕ} [NeZero n] (L R : (ZMod n)ˣ) :
    productOutput L R = sourceSEFFactorOrFailure n (L/R) := by
  classical
  have same : L/R=1 ↔ L=R := div_eq_one
  have opp : L/R=-1 ↔ L= -R := by rw [div_eq_iff_eq_mul];simp
  simp only [sourceSEFFactorOrFailure,productOutput,same,opp]
  split
  · rfl
  congr 1
  let g : ZMod n := ((L/R:(ZMod n)ˣ):ZMod n)-1
  have diff : (L:ZMod n)-(R:ZMod n) = g*(R:ZMod n) := by
    dsimp [g];rw [sub_mul,one_mul,← Units.val_mul];simp
  change Nat.gcd ((L:ZMod n)-(R:ZMod n)).val n = Nat.gcd g.val n
  rw [diff,ZMod.val_mul,← Nat.gcd_rec n _,Nat.gcd_comm]
  exact (ZMod.val_coe_unit_coprime R).gcd_mul_right_cancel g.val

theorem extraction_law {n y : ℕ} [NeZero n] (hv : SourceSEFValid n y) (d : (ZMod n)ˣ)
    (r : Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) :
    let J:=relationSupport d (fun i=>r i^2)
    productOutput (leftProduct d r J) (rightProduct hv d r J) =
      sourceSEFFactorOrFailure n (relationGamma hv d r) := by
  dsimp only
  rw [relationGamma_products,productOutput_eq]
end AntStatements.Ch15.SEFParityRows
