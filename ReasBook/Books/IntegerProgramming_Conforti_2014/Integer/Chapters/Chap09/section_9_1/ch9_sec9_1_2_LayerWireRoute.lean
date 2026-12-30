/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireFixed

namespace FlatnessBits.LayerWireRoute
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}
open FixedProjection (direction)
open LayerWireFixed

abbrev Handler := Bits → Option (Bits × ℕ)

/-- The non-full-dimensional part of the classification. Other cases
return no result so they cannot be treated as evidence of infeasibility. -/
def act (f : Handler) (missing : Bits) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) (xs : Bits) := do
  let (k,t) ← RowClassification.inspect A b xs
  match k with
  | .empty =>
    let (y,u) := RoutineRun.attach [] missing
    return (y,t+u)
  | .fixed i =>
    let (x,u) ← generate A b i
    let (y,v) ← f x
    return (y,t+u+v)
  | .full | .unbounded => none

def dispatch (f : Handler) (missing : Bits) (xs : Bits) : SystemReader.Input → Option (Bits × ℕ)
  | ⟨_,0,_,_⟩ => none
  | ⟨_,_+1,A,b⟩ => act f missing A b xs

def loadWith (g : Bits → SystemReader.Input → Option (Bits × ℕ)) (xs : Bits) := do
  let (x,y,t) ← CanonicalStacks.copy xs
  let (s,u) ← CanonicalInput.decode x
  let (z,v) ← g y s
  return (z,t+u+v)

def route (f : Handler) (missing : Bits) := loadWith (dispatch f missing)

theorem loaded (g : Bits → SystemReader.Input → Option (Bits × ℕ)) (xs : Bits)
    (s : SystemReader.Input) {z : Bits} {u v : ℕ}
    (hu : CanonicalInput.decode xs = some (s,u))
    (hv : g xs s = some (z,v)) :
    loadWith g xs = some (z,5*xs.length+3+u+v) := by
  simp only [loadWith, CanonicalStacks.copied, hu, hv, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]

theorem routed (f : Handler) (missing : Bits) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) {z : Bits} {u v : ℕ}
    (hu : CanonicalInput.decode (system A b) = some (⟨m,n+1,A,b⟩,u))
    (hv : act f missing A b (system A b) = some (z,v)) :
    route f missing (system A b) = some (z,5*(system A b).length+3+u+v) := by
  exact loaded (dispatch f missing) _ _ hu hv

theorem classified (f : Handler) (missing : Bits) (P : Bits → Prop)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (hi : interior (rational_matrix_polyhedron A b) = ∅)
    (hz : rational_matrix_polyhedron A b = ∅ → P missing)
    (q : Polynomial ℕ)
    (hf : ∀ i, scan A b = some i → ∃ y v,
      f (DirectionBits.input A b (direction A i)) = some (y,v) ∧ P y ∧
        v ≤ q.eval (size A b (direction A i)))
    {k : WordCases.Case m} {t : ℕ}
    (ht : RowClassification.inspect A b (system A b) = some (k,t))
    (hk : RowClassification.correct A b k) :
    ∃ y w, act f missing A b (system A b) = some (y,w) ∧ P y ∧
      w ≤ t + (2 * missing.length + 2) + (budget n).eval (rational_linear_system_encoding_size A b)
        + q.eval ((width n).eval (rational_linear_system_encoding_size A b)) := by
  cases k with
  | empty =>
    refine ⟨missing,t+(2*missing.length+2),?_,hz hk,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
    simp [act,ht,RoutineRun.attached]
  | unbounded => exact False.elim (hk.2 hc.isBounded)
  | full => exact False.elim (hk.2.ne_empty hi)
  | fixed i =>
    obtain ⟨u,hu,bu⟩ := generated A b i
    obtain ⟨y,v,hv,hy,bv⟩ := hf i hk.2.2.1
    have h := bv.trans (evalMono q (sized A b i))
    refine ⟨y,t+u+v,?_,hy,Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ _) bu) h⟩
    simp only [act,ht,hu,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

end FlatnessBits.LayerWireRoute
