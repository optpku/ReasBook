/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainDirection

namespace FlatnessBits.PlainProject
open SystemReader BranchTape PlainDirection
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

/-- The extrema program reads the combined word returned by the writer.
This function never rebuilds that word from a typed vector and matrix. -/
def consume (d : Fin (n + 1) → ℤ) (xs : Bits) : Option (ProjectedLayers.Result n × ℕ) := do
  let (a,t) ← DirectionExtrema.run n xs
  match a with
  | none => return (none,t)
  | some (l,u) =>
    let (out,v) ← LayerBatch.run A b d l u
    return (some out,t+v)

theorem same (d : Fin (n + 1) → ℤ) (xs : Bits) :
    consume A b d (Binary.frame (vector d) ++ xs) = ProjectedLayers.run A b d xs := by
  rfl

def expand (d : Fin (n + 1) → ℤ) : Option (Queue (n + 1) × ℕ) := do
  let a := write ⟨m,n + 1,A,b⟩ d
  let (r,t) ← consume A b d a.1
  let (rs,u) ← LayerFrontier.run r
  return (rs,a.2+t+u)

def project : (s : Input) → (Fin s.n → ℤ) → Option (Queue s.n × ℕ)
  | ⟨_,0,_,_⟩,_ => none
  | ⟨_,_+1,A,b⟩,d => expand A b d

def sourceCost (s : Input) := MagnitudeStream.cost (SystemStream.layout s)

theorem paid (s : Input) : s.encode.length < sourceCost s := by
  have h := SystemStream.execution s
  unfold MagnitudeStream.emit at h
  have he : s.encode.length < 0 + sourceCost s := (cost_bounds h).2.2
  rwa [Nat.zero_add] at he

def settle (x : Option (ProjectedLayers.Result n × ℕ)) (w : ℕ) : Option (Queue (n + 1) × ℕ) := do
  let (r,i) ← x
  let (z,j) ← LayerFrontier.run r
  return (z,w+i+j)

theorem new_run (d : Fin (n + 1) → ℤ) :
    let s : Input := ⟨m,n + 1,A,b⟩
    expand A b d = settle (ProjectedLayers.run A b d s.encode) (write s d).2 := by
  have h := (written ⟨m,n + 1,A,b⟩ d).2.1
  dsimp only
  unfold expand
  dsimp only
  rw [h, same]
  rfl

theorem emitted (s : Input) : EmitSystem.run s = some (s.encode,sourceCost s) :=
  SystemStream.execution s

private theorem bind_given {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem old_run (d : Fin (n + 1) → ℤ) :
    let s : Input := ⟨m,n + 1,A,b⟩
    ProjectedFrontier.run A b d = settle (ProjectedLayers.run A b d s.encode) (sourceCost s) := by
  dsimp only
  unfold ProjectedFrontier.run
  refine bind_given (emitted ⟨m,n + 1,A,b⟩) ?_
  rfl

theorem both (x : Option (ProjectedLayers.Result n × ℕ)) (u v : ℕ) :
    (settle x u = none ∧ settle x v = none) ∨
      ∃ rs t, settle x u = some (rs,u+t) ∧ settle x v = some (rs,v+t) := by
  rcases x with _|⟨r,i⟩
  · exact .inl ⟨rfl,rfl⟩
  simp only [settle, Option.bind_eq_bind, Option.bind_some]
  rcases LayerFrontier.run r with _|⟨z,j⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨z,i+j,by rw [← Nat.add_assoc];rfl,by rw [← Nat.add_assoc];rfl⟩

/-- The two versions agree on rejection. In every successful expansion
only the input preparation changes. All later calls and costs coincide. -/
theorem identical (s : Input) (d : Fin s.n → ℤ) :
    (project s d = none ∧ PathCarry.children s d = none) ∨
    ∃ rs t, project s d = some (rs,(write s d).2+t) ∧
      PathCarry.children s d = some (rs,sourceCost s+t) := by
  obtain ⟨m, _|n,A,b⟩ := s
  · exact .inl ⟨rfl,rfl⟩
  rw [project, PathCarry.children, new_run, old_run]
  exact both _ _ _

theorem bound (amp : ℕ → ℕ → ℕ) (ha : ∀ k t, 32 * t ≤ amp k t) :
    ReturnControl.FrontierBound amp project := by
  intro k s xs d tail u v hd _
  rcases identical s d with h | ⟨rs,t,hx,hy⟩
  · exact .inl h
  have hi := read_cost hd
  have hj := (written s d).2.2.2.2
  have hl := paid s
  exact .inr ⟨rs,_,_,hx,hy, Nat.le_trans (by omega) (ha k (u+v+(sourceCost s+t)))⟩

end FlatnessBits.PlainProject
