/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassTransition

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


open FlatnessGeometry FromReduction
attribute [local irreducible] transition IntegerTable.full Forward.program

def solver (r s p q : Polynomial ℕ) := IntegerTable.full r s (transition p q)

/-- Charge the entire second phase, beginning at the rational ellipsoid input. -/
theorem ellipsoid_trace : ∃ r s p q f : Polynomial ℕ, ∀ {d : ℕ}
    (M : Shape d) (x : Fin d → ℚ), IsUnit M.det →
    ∃ (t : ℕ) (c : Cert (E M x)),
      Trace (solver r s p q) (system M x) (encodeSharp c) t ∧
      (system M x).length + t + (encodeSharp c).length ≤
        f.eval (rational_linear_system_encoding_size M x) := by
  obtain ⟨r,s,hr⟩ := sizes
  obtain ⟨p,hp⟩ := enough
  obtain ⟨q,hq⟩ := Rows.fits
  obtain ⟨f,hf⟩ := IntegerTable.measured r s (transition p q) hr
  refine ⟨r,s,p,q,f,?_⟩
  intro d M x hm
  exact hf ⟨M,hm⟩ x (history _ _ hp hq)

attribute [local irreducible] solver
theorem polytope_trace : ∃ r s p q f : Polynomial ℕ, ∀ {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (C : Shape d) (a : Fin d → ℚ) (_ : IsUnit C.det) (t u : ℕ)
      (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))),
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      Trace Forward.program (system A b) (system (innerMatrix C) a) t ∧
      Trace (solver r s p q) (system (innerMatrix C) a) (encodeCertificate c) u ∧
      (system A b).length + t + (system (innerMatrix C) a).length + u +
        (encodeCertificate c).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨v,hv⟩ := Forward.measured
  obtain ⟨r,s,p,q,w,hw⟩ := ellipsoid_trace
  refine ⟨r,s,p,q,v + w.comp v,?_⟩
  intro m d A b hi hc
  obtain ⟨t,ht,⟨C,a,h,hin,hout,he,_⟩,hb⟩ := hv A b hi hc
  rw [he] at ht hb
  obtain ⟨u,c,hu,hc'⟩ := hw (innerMatrix C) a (innerMatrix_nonsingular h)
  refine ⟨C,a,h,t,u,liftCertificate h hin hout c,hin,hout,ht,?_,?_⟩
  · rw [encodeCertificate,liftCertificate_preserves_data]
    exact hu
  · have hx := hc'.trans (evalMono w ((size_bounds (innerMatrix C) a).1.trans
      ((Nat.le_add_left _ _).trans hb)))
    rw [eval_add,eval_comp,encodeCertificate,liftCertificate_preserves_data]
    change _ + (encodeSharp c).length ≤ _
    omega

end FlatnessBits.IntegerTable.Passes
