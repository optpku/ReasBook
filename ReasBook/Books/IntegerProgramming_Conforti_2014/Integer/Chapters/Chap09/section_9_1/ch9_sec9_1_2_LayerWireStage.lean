/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireRead

namespace FlatnessBits.LayerWireStage
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}
open LayerFeedstock (reader)

def invoke (n : ℕ) (xs : Bits) (d : Fin (n + 1) → ℤ) (s : SystemReader.Input) :=
  if h : s.n = n + 1 then
    let A : Matrix (Fin s.m) (Fin (n + 1)) ℚ :=
      cast (congrArg (fun k => Matrix (Fin s.m) (Fin k) ℚ) h) s.A
    PlainProject.consume A s.b d xs
  else none

/-- The input copy is kept for the graph program. Decode the working
copy for the typed arithmetic which is still orchestrated by the host. -/
def source (n : ℕ) (xs : Bits) := do
  let (x,y,t) ← CanonicalStacks.copy xs
  let (d,s,u) ← LayerWireRead.decode n x
  let (r,v) ← invoke n y d s
  return (r,t+u+v)

theorem wire (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (d : Fin (n+1) → ℤ) :
    (DirectionBits.input A b d).length ≤ 5 * size A b d + (2*(n+1).size+3) := by
  rw [DirectionBits.input,List.length_append,SystemFrames.frame_length,
    RestoreSize.vector_bits,size]
  have := (size_bounds A b).2
  omega

theorem trace (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (d : Fin (n+1) → ℤ)
    {r : ProjectedLayers.Result n} {u v : ℕ}
    (hu : LayerWireRead.decode n (DirectionBits.input A b d) = some (d,⟨m,n+1,A,b⟩,u))
    (hv : ProjectedLayers.run A b d (system A b) = some (r,v)) :
    source n (DirectionBits.input A b d) =
      some (r,5*(DirectionBits.input A b d).length+3+u+v) := by
  have he : invoke n (DirectionBits.input A b d) d ⟨m,n+1,A,b⟩ = some (r,v) := by
    rw [invoke,dif_pos rfl]
    exact hv
  simp only [source,CanonicalStacks.copied,hu,he,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ r t, source n (DirectionBits.input A b d) = some (r,t) ∧
      (reader n).Emits (LayerShare.input r) (DescentShared.raw A b d) ∧
      t + (LayerShare.input r).length ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LayerWireRead.measured n
  obtain ⟨q,hq⟩ := LayerFeedstock.certified n
  refine ⟨5*(5*X+C (2*(n+1).size+3))+3+p+2*q,?_⟩
  intro m A b hc d hd
  obtain ⟨u,hu,bu⟩ := hp A b d
  obtain ⟨r,v,hv,hr,bv⟩ := hq A b hc d hd
  refine ⟨r,_,trace A b d hu hv,hr,?_⟩
  have hw := wire A b d
  have := LayerShare.bound r
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  omega

end FlatnessBits.LayerWireStage
