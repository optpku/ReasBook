/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltRounds
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerEllipsoid

namespace FlatnessBits.HaltEllipsoid
open Columns Conforti96 Polynomial FlatnessGeometry
open WordEllipsoid (regular unit)
open SwapEllipsoid (region)
variable {n : ℕ}

def run (B : RationalBasis n) : Option (Change n × ℕ) := do
  let (xs,_,t) := HaltRounds.run B
  let (V,[],u) ← MatrixWrite.decode n xs | none
  return (V,t+u)

theorem run_eq : @run n = @SwapEllipsoid.run n := by
  unfold run SwapEllipsoid.run
  rw [HaltRounds.run_eq]
  rfl

def solve (B : RationalBasis n) (a : Fin n → ℚ) : Option (Bits × ℕ) := do
  let (V,t) ← run B
  let (z,u) ← WordSingleChange.run B.basisMatrix a V
  return (z,t+u)

theorem solve_eq : @solve n = @SwapEllipsoid.solve n := by
  unfold solve SwapEllipsoid.solve
  rw [run_eq]

variable (C : Shape n) (a : Fin n → ℚ)
def displacement : Option (Bits × ℕ) :=
  let test := regular C
  if h : test.1 = true then do
    let (z,t) ← solve ⟨C,unit C h⟩ a
    return (z,test.2+t)
  else none

theorem displacement_eq : @displacement n = @SwapEllipsoid.displacement n := by
  unfold displacement SwapEllipsoid.displacement
  rw [solve_eq]

def image : Option (Bits × ℕ) := do
  let (D,t) ← WordShapeInverse.run C
  let (z,u) ← displacement D a
  return (z,t+u)

theorem image_eq : @image n = @SwapEllipsoid.image n := by
  unfold image SwapEllipsoid.image
  rw [displacement_eq]

def onTape (k : ℕ) (mode : Bool) (xs : Bits) (hx : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) := do
  let (s,t) := DirectHeader.systemInput k xs hx
  if h : s.n = s.m then
    let D : Shape s.m := h ▸ s.A
    let (y,u) ← if mode then image D s.b else displacement D s.b
    return (y,t+u)
  else none


theorem onTape_eq : onTape = MarkerEllipsoid.onTape := by
  funext k mode xs h
  simp only [onTape,MarkerEllipsoid.onTape,image_eq,displacement_eq]

theorem from_canonical (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape d) (b : Fin d → ℚ)
    (mode : Bool), IsUnit D.det → ∃ (c : FromReduction.Cert (region D b mode)) (t : ℕ),
      onTape d mode (system D b) ⟨⟨d,d,D,b⟩,rfl,le_rfl⟩ = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (system D b).length := by
  rw [onTape_eq]
  exact MarkerEllipsoid.from_canonical d

end FlatnessBits.HaltEllipsoid
