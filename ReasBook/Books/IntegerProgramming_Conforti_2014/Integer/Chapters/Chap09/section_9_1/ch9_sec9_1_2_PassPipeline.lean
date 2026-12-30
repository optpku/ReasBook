/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassAudit

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}


open FlatnessGeometry
attribute [local irreducible] solver Forward.program

theorem exact_pair {g h : BitRoutine} {x y z : Bits} {t u : ℕ}
    (ht : Trace g x y t) (hu : Trace h y z u) (b c : Polynomial ℕ) (l : ℕ) :
    (Pipeline.mk ⟨g.code,b⟩ ⟨h.code,c⟩).runPair x l =
      if t + u ≤ l then some (z,t + u) else none := by
  have h₁ := ht.2.2 l
  have h₂ := hu.2.2 (l - t)
  rw [IndexedCode.exact_run] at h₁ h₂
  by_cases htl : t ≤ l
  · rw [if_pos htl] at h₁
    by_cases hul : u ≤ l - t
    · rw [if_pos hul] at h₂
      simp [Pipeline.runPair,h₁,h₂,show t + u ≤ l by omega]
    · rw [if_neg hul] at h₂
      simp [Pipeline.runPair,h₁,h₂,show ¬ t + u ≤ l by omega]
  · rw [if_neg htl] at h₁
    simp [Pipeline.runPair,h₁,show ¬ t + u ≤ l by omega]

theorem paid_pair {g h : BitRoutine} {x y z : Bits} {t u : ℕ}
    (ht : Trace g x y t) (hu : Trace h y z u)
    {b c : Polynomial ℕ} (hb : ∀ k, b.eval k = g.fuel k) (hc : ∀ k, c.eval k = h.fuel k) :
    let s := Pipeline.mk ⟨g.code,b⟩ ⟨h.code,c⟩
    s.runPair x (s.bound.eval x.length) = some (z,t + u) := by
  intro s
  have ha := ht.1
  have hd := hu.1
  rw [IndexedCode.compute,IndexedCode.exact_run] at ha hd
  have hs : s.Produces x z := Pipeline.compose (s := s)
    (to_solver (a := g) b hb ⟨t,ha⟩) (to_solver (a := h) c hc ⟨u,hd⟩)
  obtain ⟨k,hk⟩ := hs
  have he := exact_pair ht hu b c (s.bound.eval x.length)
  change s.runPair _ _ = _ at he
  rw [hk] at he
  split at he
  · exact hk.trans he
  · contradiction

theorem pipeline : ∃ (s : Pipeline) (f : Polynomial ℕ), ∀ {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
      (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
      s.runPair (system A b) (s.bound.eval (system A b).length) = some (encodeCertificate c,t) ∧
      (system A b).length + t + (encodeCertificate c).length ≤
        f.eval (rational_linear_system_encoding_size A b) ∧
      ∀ l, s.runPair (system A b) l =
        if t ≤ l then some (encodeCertificate c,t) else none := by
  obtain ⟨r,s,p,q,f,h⟩ := polytope_trace
  obtain ⟨v,hv⟩ := Forward.program.polynomial
  obtain ⟨w,hw⟩ := (solver r s p q).polynomial
  refine ⟨⟨⟨Forward.program.code,v⟩,⟨(solver r s p q).code,w⟩⟩,f,?_⟩
  intro m d A b hi hc
  obtain ⟨C,a,_,t,u,c,_,_,ht,hu,hb⟩ := h A b hi hc
  exact ⟨c,t + u,paid_pair ht hu hv hw,by omega,exact_pair ht hu v w⟩

end FlatnessBits.IntegerTable.Passes
