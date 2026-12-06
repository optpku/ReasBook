/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieve
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.QuadraticSieveProgram
open ANTLocal.QuadraticSieve ANTLocal.SmoothRelations ANTLocal.IntRAM ANTLocal.RandomIntRAM
attribute [local instance] Classical.propDecidable
def certificateOutput (n y z : ℕ) (out : List ℤ) : Prop :=
  ∃ ss : Fin ((primeBase y).card+1) → ℕ, Function.Injective ss ∧
    (∀ i, Good n y z (ss i)) ∧
    ∃ c : Fin ((primeBase y).card+1) → Fin 2,
      (∃ i, c i≠0) ∧
      (∀ p∈primeBase y, Even (∑ i, (c i).val*(value n (ss i)).factorization p)) ∧
      ∃ A B γ : (ZMod n)ˣ,
        (A:ZMod n)=∏ i, ((ss i+Nat.sqrt n:ℕ):ZMod n)^(c i).val ∧
        (B:ZMod n)=∏ p∈primeBase y,
          (p:ZMod n)^((∑ i, (c i).val*(value n (ss i)).factorization p)/2) ∧
        γ=A/B ∧ γ^2=1 ∧
        out=[1,(γ.val.val:ℤ),
          if γ=1 ∨ γ = -1 then 0 else (Nat.gcd (γ.val-1).val n:ℤ)] ++
          (List.ofFn ss).map Int.ofNat ++ (List.ofFn c).map (fun b => (b.val:ℤ))
def Output (n y z : ℕ) (out : List ℤ) : Prop :=
  (goodCount n y z<(primeBase y).card+1 ∧ out=[0]) ∨ certificateOutput n y z out
def size (n y z : ℕ) : ℕ := bitLength (n:ℤ)+bitLength (y:ℤ)+bitLength (z:ℤ)
def Implements (code : RandomIntRAM.Program) : Prop :=
  ∃ C d storeC storeD : ℕ, 0<C ∧ ∀ n y z : ℕ, 1<n → 2≤y → y≤z →
    (∀ p∈primeBase y, Nat.Coprime p n) →
    ExpectedWithin code [(n:ℤ),(y:ℤ),(z:ℤ)] (Output n y z)
      (C*((z:ℝ≥0∞)+((primeBase y).card:ℝ≥0∞)^3)*(size n y z:ℝ≥0∞)^d) storeC storeD
def selectedZ (n y : ℕ) : ℕ :=
  Nat.ceil (2*((primeBase y).card+1:ℕ)/heuristicDensity n y)
def sparseY (n : ℕ) : ℕ := Nat.floor (Real.exp ((1/2:ℝ)*subexpScale n))
end ANTLocal.QuadraticSieveProgram
