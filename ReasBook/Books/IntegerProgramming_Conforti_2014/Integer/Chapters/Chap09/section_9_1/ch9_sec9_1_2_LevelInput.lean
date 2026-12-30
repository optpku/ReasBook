/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelProjection

namespace FlatnessBits.LevelInput
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open DescentShared (raw)

def invoke (n : ℕ) (xs : Bits) (d : Fin (n+1) → ℤ) (s : SystemReader.Input) :=
  if h : s.n = n+1 then
    let A : Matrix (Fin s.m) (Fin (n+1)) ℚ :=
      cast (congrArg (fun k => Matrix (Fin s.m) (Fin k) ℚ) h) s.A
    LevelProjection.run A s.b d xs
  else none

def readWith (n : ℕ)
    (g : Bits → (Fin (n+1) → ℤ) → SystemReader.Input → Option (Bits × ℕ)) (xs : Bits) := do
  let (x,y,t) ← CanonicalStacks.copy xs
  let (d,s,u) ← LayerWireRead.decode n x
  let (r,v) ← g y d s
  return (r,t+u+v)

def read (n : ℕ) := readWith n (invoke n)

theorem read_ok (n : ℕ)
    (g : Bits → (Fin (n+1) → ℤ) → SystemReader.Input → Option (Bits × ℕ)) {xs ys : Bits}
    {d : Fin (n+1) → ℤ} {s : SystemReader.Input} {u v : ℕ}
    (hu : LayerWireRead.decode n xs = some (d,s,u)) (hv : g xs d s = some (ys,v)) :
    readWith n g xs = some (ys,5*xs.length+3+u+v) := by
  simp only [readWith,CanonicalStacks.copied,hu,hv,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ t, read n (DirectionBits.input A b d) = some (raw A b d,t) ∧
      (raw A b d).length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LayerWireRead.measured n
  obtain ⟨q,hq⟩ := LevelProjection.exact n
  refine ⟨5*(5*X+C (2*(n+1).size+3))+3+p+q,?_⟩
  intro m A b hc d hd
  obtain ⟨u,hu,bu⟩ := hp A b d
  obtain ⟨v,hv,bv,cv⟩ := hq A b hc d hd
  have he : invoke n (DirectionBits.input A b d) d ⟨m,n+1,A,b⟩ = some (raw A b d,v) := by
    rw [invoke,dif_pos rfl]
    exact hv
  refine ⟨_,read_ok n (invoke n) hu he,bv.trans_le (Nat.le_add_left _ _),?_⟩
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (LayerWireStage.wire A b d)) le_rfl) bu) cv

end FlatnessBits.LevelInput
