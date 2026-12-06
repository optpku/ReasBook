/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Final chapter notes: fast-arithmetic AKS bounds, the improvements in r,
the conditional Sophie-Germain bound, and the different Lenstra–Pomerance
algorithm. The selected r includes the gcd exit of Fig.21.1, not just its
large-order alternative. Algorithm complexity means actual finite binary-RAM
execution, with constants uniform in n. -/
@[expose] public section
namespace ANTLocal.Ch21.FastPrimality
open Polynomial ANTLocal.IntRAM
def GoodR (n r : ℕ) : Prop :=
  1<r ∧ (1<Nat.gcd n r ∨ ∃ h : Nat.Coprime n r,
    4*bitLength (n:ℤ)^2 < orderOf (ZMod.unitOfCoprime n h))
noncomputable def selectedR (n : ℕ) : ℕ := sInf {r | GoodR n r}
def PerfectPower (n : ℕ) : Prop := ∃ a b : ℕ, 1<a ∧ 1<b ∧ a^b=n
noncomputable def PassedCongruences (n r : ℕ) : Prop :=
  ∀ j : ℕ, 1≤j → j≤2*bitLength (n:ℤ)*Nat.sqrt r+1 →
    (X^r-1 : (ZMod n)[X]) ∣ (X+C (j:ZMod n))^n-(X^n+C (j:ZMod n))
noncomputable def AKSAccepts (n : ℕ) : Prop :=
  ¬ PerfectPower n ∧ (selectedR n=n ∨
    Nat.Coprime n (selectedR n) ∧ PassedCongruences n (selectedR n))
theorem selectedR_spec (n : ℕ) (hn : 1<n) :
    GoodR n (selectedR n) ∧ ∀ r, GoodR n r → selectedR n≤r := by sorry
theorem aks_correct (n : ℕ) (hn : 1<n) : AKSAccepts n ↔ n.Prime := by sorry
noncomputable def output (n : ℕ) : List ℤ := by
  classical
  exact [(selectedR n:ℤ), if AKSAccepts n then 1 else 0]

theorem r_fifth_power : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1<n →
    (selectedR n:ℝ) ≤ C*(bitLength (n:ℤ):ℝ)^5 := by sorry
theorem r_cube_fouvry : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1<n →
    (selectedR n:ℝ) ≤ C*(bitLength (n:ℤ):ℝ)^3 := by sorry

def SophieGermainDensity : Prop :=
  ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ x : ℕ, N≤x →
    c*(x:ℝ)/(Real.log x)^2 ≤
      ((Finset.Icc 2 x).filter (fun p => p.Prime ∧ (2*p+1).Prime)).card
theorem r_square_conditional (hSG : SophieGermainDensity) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1<n →
      (selectedR n:ℝ) ≤ C*(bitLength (n:ℤ):ℝ)^2 := by sorry

theorem fast_aks_implementation :
    ∃ code : Program, ∃ storeC storeD : ℕ,
      ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, 1<n → N≤n →
        ComputesWithin code [(n:ℤ)] (output n)
          (C*Real.rpow (selectedR n) (3/2+ε)*Real.rpow (bitLength (n:ℤ)) (3+ε))
          storeC storeD ∧
        ComputesWithin code [(n:ℤ)] (output n)
          (C*Real.rpow (bitLength (n:ℤ)) (21/2+ε)) storeC storeD ∧
        ComputesWithin code [(n:ℤ)] (output n)
          (C*Real.rpow (bitLength (n:ℤ)) (15/2+ε)) storeC storeD := by sorry

theorem conditional_sixth_power (hSG : SophieGermainDensity) :
    ∃ code : Program, ∃ storeC storeD : ℕ,
      ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, 1<n → N≤n →
        ComputesWithin code [(n:ℤ)] (output n)
          (C*Real.rpow (bitLength (n:ℤ)) (6+ε)) storeC storeD := by sorry

theorem lenstra_pomerance_sixth_power :
    ∃ code : Program, ∃ storeC storeD : ℕ,
      ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, 1<n → N≤n →
        ∃ out : ℤ, ((n.Prime ∧ out=1) ∨ (¬ n.Prime ∧ out=0)) ∧
          ComputesWithin code [(n:ℤ)] [out]
            (C*Real.rpow (bitLength (n:ℤ)) (6+ε)) storeC storeD := by sorry
end ANTLocal.Ch21.FastPrimality
