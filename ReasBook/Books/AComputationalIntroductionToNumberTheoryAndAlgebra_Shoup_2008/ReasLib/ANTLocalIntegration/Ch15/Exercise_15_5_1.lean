/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieve
public import Mathlib.Algebra.Group.Even
/-! Good sieve values supply actual square relations. Linear dependence
of k+1 parity rows gives a computed square root of one; its nontriviality
is not guaranteed by this passage. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SieveRelations
open ANTLocal.QuadraticSieve ANTLocal.SmoothRelations
theorem polynomial_relation (n s : ℕ) (hn : 1<n) (hs : 1≤s) :
    (value n s:ZMod n)=((s+Nat.sqrt n:ℕ):ZMod n)^2 := by sorry
theorem parity_relation_root (n y z : ℕ) (hn : 1<n)
    (hbase : ∀ p∈primeBase y, Nat.Coprime p n)
    (ss : Fin ((primeBase y).card+1) → ℕ) (hdistinct : Function.Injective ss)
    (hgood : ∀ i, Good n y z (ss i)) :
    ∃ c : Fin ((primeBase y).card+1) → Fin 2,
      (∃ i, c i≠0) ∧
      (∀ p∈primeBase y, Even (∑ i, (c i).val*(value n (ss i)).factorization p)) ∧
      ∃ A B γ : (ZMod n)ˣ,
        (A:ZMod n)=∏ i, ((ss i+Nat.sqrt n:ℕ):ZMod n)^(c i).val ∧
        (B:ZMod n)=∏ p∈primeBase y,
          (p:ZMod n)^((∑ i, (c i).val*(value n (ss i)).factorization p)/2) ∧
        γ=A/B ∧ γ^2=1 := by sorry

/-- A nontrivial square root from the relation stage splits the input. -/
theorem split_from_nontrivial_root (n : ℕ) (hn : 1 < n)
    (γ : (ZMod n)ˣ) (hsq : γ^2 = 1) (hpos : γ ≠ 1) (hneg : γ ≠ -1) :
    let d := Nat.gcd ((γ : ZMod n)-1).val n
    1 < d ∧ d < n ∧ d ∣ n := by sorry

end ANTLocal.Ch15.SieveRelations
