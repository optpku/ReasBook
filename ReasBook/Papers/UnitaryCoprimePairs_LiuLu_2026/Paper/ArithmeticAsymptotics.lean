/-
Authors: Yankun Wang
-/

import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import UnitaryCoprimePairs_LiuLu_2026.Paper.Decidability

/-! Source-facing constants and counting functions. Infinite products are
literal `tprod` values; no convergence or asymptotic estimate is assumed. -/
namespace Paper

noncomputable def primeProduct (l : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ Nat.Coprime p l}, f (p.val : ℝ)

noncomputable def phi (l : ℕ) : ℝ := (Nat.totient l : ℝ)
noncomputable def muStar (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card
noncomputable def tau (d : ℕ) : ℝ := d.divisors.card

def delta (s t : ℕ) : ℕ := s / Nat.gcd s t

noncomputable def cSemi (l : ℕ) : ℝ :=
  phi l / (l : ℝ)^3 * primeProduct l (fun p => 1 - 1 / (p * (p+1)))
noncomputable def a1Semi (l : ℕ) : ℝ :=
  phi l ^ 2 / (l : ℝ)^5 * primeProduct l (fun p =>
    1 - 2 / (p * (p+1)) + (p^2+1)/(p^2*(p+1)*(p^2+p+1)))
noncomputable def a2Semi (l : ℕ) : ℝ :=
  phi l ^ 2 / (l : ℝ)^5 * primeProduct l (fun p =>
    1 - 2 / (p * (p+1)) + 1 / ((p+1)*(p^2+p+1)))
noncomputable def a3Semi (l : ℕ) : ℝ :=
  phi l / (l : ℝ)^4 * primeProduct l (fun p =>
    1 - 2 / (p*(p+1)) + 1/(p*(p^2+p+1)))
noncomputable def a4Semi (l : ℕ) : ℝ :=
  phi l ^ 2 / (l : ℝ)^4 * primeProduct l (fun p =>
    1 - 1 / (p*(p+1)) - 1/(p^2*(p+1)))
noncomputable def cUnitary (l : ℕ) : ℝ :=
  phi l ^ 2 / (l : ℝ)^4 * primeProduct l (fun p =>
    1 - 1/(p*(p+1)) + 1/(p^2*(p+1)))
noncomputable def aUnitary (l : ℕ) : ℝ :=
  phi l ^ 3 / (l : ℝ)^6 * primeProduct l (fun p =>
    1 - 2/(p*(p+1)) + 2/(p^2*(p+1)) + (p-1)^2/(p^3*(p^2+p+1)))

/-- A_x(d;q), positive integers t at most the real bound x. -/
noncomputable def countA (x : ℝ) (d q : ℕ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun t =>
    Nat.IsUnitaryDivisor t d ∧ Nat.Coprime t q)).card

noncomputable def countB (x : ℝ) (d₁ d₂ q : ℕ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun t =>
    d₁ ∣ t ∧ Nat.IsUnitaryDivisor t d₂ ∧ Nat.Coprime t q)).card

noncomputable def countC (x : ℝ) (d₁ d₂ q : ℕ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun t =>
    Nat.IsUnitaryDivisor t d₁ ∧ Nat.IsUnitaryDivisor t d₂ ∧ Nat.Coprime t q)).card

noncomputable def factorA (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))

noncomputable def factorB (d₁ d₂ : ℕ) : ℝ :=
  ∏ p ∈ d₂.primeFactors, (1 - (Nat.gcd p (delta d₁ d₂) : ℝ) / (p : ℝ))

noncomputable def factorC (d₁ d₂ : ℕ) : ℝ :=
  (∏ p ∈ d₁.primeFactors.filter (fun p => Nat.Coprime p d₂), (1 - 1/(p:ℝ))) *
  (∏ p ∈ d₂.primeFactors.filter (fun p => Nat.Coprime p d₁), (1 - 1/(p:ℝ))) *
  (∏ p ∈ (Nat.gcd d₁ d₂).primeFactors,
    (1 - (Nat.gcd p (delta d₁ d₂) : ℝ)/(p:ℝ) -
      (Nat.gcd p (delta d₂ d₁) : ℝ)/(p:ℝ) + 1/(p:ℝ)))

/-- Absolute O constants independent of x,d,q; source Lemma 2.1, all three claims. -/
def entry17 : Prop :=
  (∃ K > (0:ℝ), ∀ (x : ℝ) (d q : ℕ), 1 < x → 0 < d → 0 < q →
    Nat.Coprime d q →
    |countA x d q - x * phi q / ((d:ℝ)*q) * factorA d| ≤ K * tau (d*q)) ∧
  (∃ K > (0:ℝ), ∀ (x : ℝ) (d₁ d₂ q : ℕ), 1 < x → 0 < d₁ → 0 < d₂ → 0 < q →
    Nat.Coprime d₁ q → Nat.Coprime d₂ q →
    |countB x d₁ d₂ q - x * phi q / ((Nat.lcm d₁ d₂:ℝ)*q) * factorB d₁ d₂|
      ≤ K * tau (d₂*q)) ∧
  (∃ K > (0:ℝ), ∀ (x : ℝ) (d₁ d₂ q : ℕ), 1 < x → 0 < d₁ → 0 < d₂ → 0 < q →
    Nat.Coprime d₁ q → Nat.Coprime d₂ q →
    |countC x d₁ d₂ q - x * phi q / ((Nat.lcm d₁ d₂:ℝ)*q) * factorC d₁ d₂|
      ≤ K * tau (d₁*q) * tau (d₂*q))

/-- O_{l,epsilon}(n^(-1+epsilon)), with an explicit eventual bound. -/
def AsymptoticOne (l : ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K > (0:ℝ), ∃ N : ℕ, ∀ n : ℕ,
    N ≤ n → 2 ≤ n → l ≤ n →
      |f n - a| ≤ K * (n : ℝ)^(-1+ε)

/-- O_{l,epsilon}(m^k n^(-1+epsilon)), uniformly in all m >= 2. -/
def AsymptoticTwo (l k : ℕ) (f main : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K > (0:ℝ), ∃ N : ℕ, ∀ m n : ℕ,
    2 ≤ m → N ≤ n → 2 ≤ n → l ≤ n →
      |f m n - main m n| ≤ K * (m : ℝ)^k * (n : ℝ)^(-1+ε)

end Paper
