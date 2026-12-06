/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs
/-! Source §10.2–10.3: concrete strong-liar predicates, power maps, and the
normalized rejection-sampling output law. The core statements use the standing
hypothesis that n is odd and n>1; the wrapper handles 2 and even inputs. -/
@[expose] public section
namespace ANTLocal.Primality
noncomputable section
open scoped BigOperators

def twoExponent (n : ℕ) : ℕ := (n-1).factorization 2
def oddPart (n : ℕ) : ℕ := (n-1) / 2 ^ twoExponent n

def sourceLiars (n : ℕ) : Set (ZMod n)ˣ :=
  {a | a ^ (oddPart n * 2 ^ twoExponent n) = 1 ∧
    ∀ j < twoExponent n, a ^ (oddPart n * 2 ^ (j+1)) = 1 →
      a ^ (oddPart n * 2 ^ j) = 1 ∨ a ^ (oddPart n * 2 ^ j) = -1}

def powerMap (n t j : ℕ) : (ZMod n)ˣ →* (ZMod n)ˣ :=
  powMonoidHom (t * 2^j)
def kernelCard (n t j : ℕ) : ℕ := Nat.card (powerMap n t j).ker
def liarCard (n : ℕ) : ℕ := Nat.card (sourceLiars n)

/-- The usual equivalent strong probable-prime condition. -/
def strongBase (n a : ℕ) : Prop :=
  (a : ZMod n) ^ oddPart n = 1 ∨
    ∃ j < twoExponent n, (a : ZMod n) ^ (oddPart n * 2^j) = -1

def roundAccept (n a : ℕ) : Bool := by
  classical
  exact decide (n = 2 ∨ (2 < n ∧ Odd n ∧ strongBase n a))

def acceptedBases (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n-1)).filter (fun a => roundAccept n a = true)

def oneRoundProbability (n : ℕ) : ℝ :=
  ((acceptedBases n).card : ℝ) / ((n-1 : ℕ) : ℝ)
def acceptance (n k : ℕ) : ℝ := oneRoundProbability n ^ k

def outputWeight (m k n : ℕ) : ℝ :=
  if 2 ≤ n ∧ n ≤ m then acceptance n k else 0

def normalizer (m k : ℕ) : ℝ := ∑ n ∈ Finset.Icc 2 m, acceptance n k

def rpMass (m k n : ℕ) : ℝ := outputWeight m k n / normalizer m k

def gamma (m k : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 2 m).filter (fun n => ¬ n.Prime), rpMass m k n

structure OddFactorization (n r : ℕ) where
  p : Fin r → ℕ
  e : Fin r → ℕ
  prime : ∀ i, (p i).Prime
  odd : ∀ i, Odd (p i)
  exponent_pos : ∀ i, 0 < e i
  distinct : Function.Injective p
  product_eq : n = ∏ i, p i ^ e i

def componentOrder {n r : ℕ} (F : OddFactorization n r) (i : Fin r) : ℕ :=
  F.p i ^ (F.e i-1) * (F.p i-1)
def componentH {n r : ℕ} (F : OddFactorization n r) (i : Fin r) : ℕ :=
  (componentOrder F i).factorization 2
def componentT {n r : ℕ} (F : OddFactorization n r) (i : Fin r) : ℕ :=
  componentOrder F i / 2 ^ componentH F i
/-- Case 3 uses the MINIMUM; the later factoring argument uses a maximum. -/
def minimumH {n r : ℕ} (F : OddFactorization n r) : ℕ :=
  (List.ofFn (componentH F)).foldl min (twoExponent n)

end
end ANTLocal.Primality
