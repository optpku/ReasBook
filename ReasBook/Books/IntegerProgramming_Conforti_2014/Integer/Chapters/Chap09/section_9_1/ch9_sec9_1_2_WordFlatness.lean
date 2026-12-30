/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordEllipsoidCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordEllipsoidInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPrintedLimit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_NormalizedRounding

/-! The two stages on the original rational system, without an
externally supplied ellipsoid procedure or change of coordinates.
Only the executed subroutines are metered. This is not a compilation
of the whole controller to a single finite program. -/
namespace FlatnessBits.WordFlatness
open Columns Polynomial FlatnessGeometry

theorem ellipsoid (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (C : Shape n) (a : Fin n → ℚ),
    IsUnit C.det → ∃ (c : FromReduction.Cert (E C a)) (t : ℕ),
      WordEllipsoid.run C a = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size C a) := by
  obtain ⟨p,hp⟩ := WordPrintedLimit.certified n
  obtain ⟨q,hq⟩ := WordEllipsoidCost.remaining n
  refine ⟨p+q,?_⟩
  intro C a hc
  obtain ⟨c,t,ht,hs,hb⟩ := hq C a hc
  refine ⟨c,t,ht,hs,?_⟩
  rw [eval_add]
  exact hb.trans (Nat.add_le_add ((hp _).trans (evalMono p (Nat.le_add_right _ _))) le_rfl)

theorem from_bits (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (C : Shape n) (a : Fin n → ℚ),
    IsUnit C.det → ∃ (c : FromReduction.Cert (E C a)) (t : ℕ),
      WordEllipsoidInput.run (system C a) = some (encodeSharp c,t) ∧
      (encodeSharp c).length < t ∧ t ≤ p.eval (system C a).length := by
  obtain ⟨p,hp⟩ := WordEllipsoidInput.polynomial n
  obtain ⟨q,hq⟩ := ellipsoid n
  refine ⟨p+q,?_⟩
  intro C a hc
  obtain ⟨c,t,ht,hl,hb⟩ := hq C a hc
  refine ⟨c,WordEllipsoidInput.cost C a + t,?_,by omega,?_⟩
  · rw [WordEllipsoidInput.execution,ht]
    rfl
  · rw [eval_add]
    have hs := (size_bounds C a).1
    exact Nat.add_le_add ((hp C a).trans (evalMono _ hs)) (hb.trans (evalMono _ hs))

def run (xs : Bits) : Option (Bits × ℕ) := do
  let (some (y,_),t) ← NormalizedRounding.run xs | none
  let (w,u) := RoutineRun.attach [] y
  let (z,v) ← WordEllipsoidInput.run w
  return (z,t+u+v)

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
      run (system A b) = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,_,hp⟩ := NormalizedRounding.textbook d
  obtain ⟨q,hq⟩ := from_bits d
  refine ⟨2*p+2+q.comp p,?_⟩
  intro m A b hi hk
  obtain ⟨ans,t,ht,hb,ha⟩ := hp A b
  cases ans with
  | none => exact (ha ⟨hi,hk⟩).elim
  | some r =>
    obtain ⟨y,i⟩ := r
    obtain ⟨⟨C,a,hc,hin,hout,rfl,_⟩,_⟩ := ha
    obtain ⟨c,v,hv,hl,hv'⟩ := hq _ a (innerMatrix_nonsingular hc)
    refine ⟨liftCertificate hc hin hout c,t+(2*(system (innerMatrix C) a).length+2)+v,?_,?_,?_⟩
    · rw [encodeCertificate,liftCertificate_preserves_data]
      simp [run,ht,RoutineRun.attached,hv]
      rfl
    · rw [encodeCertificate,liftCertificate_preserves_data]
      change (encodeSharp c).length < _
      omega
    · change t+(system (innerMatrix C) a).length ≤ _ at hb
      rw [eval_add,eval_add,eval_mul,eval_ofNat,eval_comp]
      exact Nat.add_le_add (by omega)
        (hv'.trans (evalMono q ((Nat.le_add_left _ _).trans hb)))

end FlatnessBits.WordFlatness
