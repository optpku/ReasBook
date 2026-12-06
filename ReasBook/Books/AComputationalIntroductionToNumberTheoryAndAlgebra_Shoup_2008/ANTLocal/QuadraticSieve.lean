/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
namespace ANTLocal.QuadraticSieve
open ANTLocal.SmoothRelations Polynomial
attribute [local instance] Classical.propDecidable
def F (n : ℕ) : ℤ[X] := (X+C (Nat.sqrt n:ℤ))^2-C (n:ℤ)
def value (n s : ℕ) : ℕ := (F n).eval (s:ℤ) |>.toNat
def Good (n y z s : ℕ) : Prop := 1≤s ∧ s≤z ∧ Smooth y (value n s)
def goodCount (n y z : ℕ) : ℕ := ((Finset.Icc 1 z).filter (Good n y z)).card
def stripFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | fuel+1, p, a => if 1<p ∧ 0<a ∧ p∣a then stripFuel fuel p (a/p) else a
def strip (p a : ℕ) : ℕ := stripFuel (max 1 a.size) p a
def roots (n p : ℕ) : List ℕ :=
  ((Finset.Icc 1 p).filter (fun r => p∣value n r)).toList
def progression (p r z : ℕ) : List ℕ :=
  if r≤z then (List.range ((z-r)/p+1)).map (fun i => r+i*p) else []
def pass (n p z : ℕ) (v : List ℕ) : List ℕ :=
  (roots n p).foldl (fun v r =>
    (progression p r z).foldl (fun v s => v.modify (s-1) (strip p)) v) v
def sieve (n y z : ℕ) : List ℕ :=
  (primeBase y).toList.foldl (fun v p => pass n p z v)
    ((List.range z).map (fun i => value n (i+1)))
def trialDivisionOutput (n y z : ℕ) : List ℤ :=
  (List.range z).map (fun i => if Good n y z (i+1) then 1 else 0)
def squareExponent (n y : ℕ) : ℝ := quadraticSieveExponent n y
def chosenY (n : ℕ) : ℕ :=
  Nat.floor (Real.exp ((1/(2*Real.sqrt 2))*subexpScale n))
def heuristicDensity (n y : ℕ) : ℝ :=
  (smoothDensity (Nat.sqrt n) y).toReal
/-- Explicit unproved relation-density hypothesis. It is not stated as an
unconditional theorem about the deterministic polynomial values. -/
def RelationDensityHeuristic (Y Z : ℕ → ℕ) : Prop :=
  Filter.Tendsto (fun n : ℕ => (goodCount n (Y n) (Z n):ℝ)/
    (heuristicDensity n (Y n)*(Z n:ℝ))) Filter.atTop (nhds 1)
end ANTLocal.QuadraticSieve
