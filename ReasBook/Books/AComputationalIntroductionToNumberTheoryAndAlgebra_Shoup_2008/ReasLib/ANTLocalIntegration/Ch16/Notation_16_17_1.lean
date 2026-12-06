/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
@[expose] public section
open scoped BigOperators
namespace ANTLocal.Ch16
def IsGCD {D : Type*} [CommMonoid D] (a b d : D) : Prop :=
  d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d
def IsLCM {D : Type*} [CommMonoid D] (a b l : D) : Prop :=
  a ∣ l ∧ b ∣ l ∧ ∀ c, a ∣ c → b ∣ c → l ∣ c
theorem common_irreducible_factorization
    {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    (a b : D) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (k : ℕ) (p : Fin k → D) (e f : Fin k → ℕ) (u v : Dˣ),
      (∀ i, Irreducible (p i)) ∧ (Pairwise fun i j ↦ ¬ Associated (p i) (p j)) ∧
      a = (u : D) * ∏ i, p i ^ e i ∧
      b = (v : D) * ∏ i, p i ^ f i ∧
      IsGCD a b (∏ i, p i ^ min (e i) (f i)) ∧
      IsLCM a b (∏ i, p i ^ max (e i) (f i)) := by sorry
end ANTLocal.Ch16
