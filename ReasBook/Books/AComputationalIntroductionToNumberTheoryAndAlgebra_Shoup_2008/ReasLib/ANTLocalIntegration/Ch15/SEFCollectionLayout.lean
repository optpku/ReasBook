/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFAugmentedLoad
import Mathlib.Tactic

/-! The exponent rows, archived roots, augmented rows and pivot flags
occupy consecutive disjoint portions of the same integer machine heap. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFCollection
open SEFProduct
open AntStatements.Ch15.SEFParityRows (entryBit encodeBit)
open ANTLocal.IntRAM (Memory)
open CRT.BitRAM (NaturalWord)

def primeCount (y : ℕ) := (primeList y).length
def columns (y : ℕ) := primeCount y+1
def rowCount (y : ℕ) := primeCount y+2
def rowWidth (y : ℕ) := columns y+rowCount y
def exponents (t y : ℕ) := t+primeCount y
def roots (t y : ℕ) := exponents t y+(rowCount y+1)*columns y
def matrix (t y w : ℕ) := roots t y+rowCount y*w
def flags (t y w : ℕ) := matrix t y w+rowCount y*rowWidth y

def eAddr (t y i : ℕ) := exponents t y+i*columns y
def aAddr (t y w i : ℕ) := roots t y+i*w
def mAddr (t y w i : ℕ) := matrix t y w+i*rowWidth y

theorem eNext (t y i : ℕ) : eAddr t y (i+1)=eAddr t y i+columns y := by simp [eAddr,Nat.add_mul,Nat.add_assoc]
theorem aNext (t y w i : ℕ) : aAddr t y w (i+1)=aAddr t y w i+w := by simp [aAddr,Nat.add_mul,Nat.add_assoc]
theorem mNext (t y w i : ℕ) : mAddr t y w (i+1)=mAddr t y w i+rowWidth y := by simp [mAddr,Nat.add_mul,Nat.add_assoc]

theorem e_before_root {i y : ℕ} (hi : i<rowCount y) (t : ℕ) : eAddr t y i+2*columns y ≤ roots t y := by
  dsimp [eAddr,roots]
  have h:=Nat.mul_le_mul_right (columns y) (show i+2≤rowCount y+1 by omega)
  rw [Nat.add_mul] at h;omega

theorem a_before_matrix {i y : ℕ} (hi : i<rowCount y) (t w : ℕ) : aAddr t y w i+w ≤ matrix t y w := by
  dsimp [aAddr,matrix]
  have h:=Nat.mul_le_mul_right w (show i+1≤rowCount y from hi)
  rw [Nat.add_mul,one_mul] at h;omega

theorem m_before_flags {i y : ℕ} (hi : i<rowCount y) (t w : ℕ) : mAddr t y w i+rowWidth y ≤ flags t y w := by
  dsimp [mAddr,flags]
  have h:=Nat.mul_le_mul_right (rowWidth y) (show i+1≤rowCount y from hi)
  rw [Nat.add_mul,one_mul] at h;omega

def coefficient (n y a d j : ℕ) : ℕ :=
  if h : j < (primeList y).length then (a*a%n*d%n).factorization (primeList y)[j] else 1

structure Counters (t y w i : ℕ) (m : Memory) : Prop where
  root : m 202=(aAddr t y w i:ℤ)
  index : m 204=(i:ℤ)
  d : m 205=(columns y:ℤ)
  row : m 206=(mAddr t y w i:ℤ)
  count : m 207=(rowCount y:ℤ)

structure History (t n y w d : ℕ) (H : List ℕ) (m : Memory) : Prop where
  fits : H.length ≤ rowCount y
  root : ∀ i (h:i<H.length), NaturalWord m (aAddr t y w i) w H[i]
  value : ∀ i (h:i<H.length) j, j<columns y → m (eAddr t y i+j)=(coefficient n y H[i] d j:ℤ)
  parity : ∀ i (h:i<H.length) j, j<columns y → m (mAddr t y w i+j)=encodeBit (entryBit (coefficient n y H[i] d j:ℤ))
  diag : ∀ i (h:i<H.length) j, j<rowCount y → m (mAddr t y w i+columns y+j)=encodeBit (decide (i=j))

theorem history_nil (t n y w d : ℕ) (m : Memory) : History t n y w d [] m where
  fits := by simp
  root := by simp
  value := by simp
  parity := by simp
  diag := by simp

end ANTLocal.Ch15.SEFCollection
