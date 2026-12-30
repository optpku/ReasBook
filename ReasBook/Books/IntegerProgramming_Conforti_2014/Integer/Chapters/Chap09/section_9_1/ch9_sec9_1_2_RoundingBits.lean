/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingLoop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemReader

/-! A single executable map from a system word to the encoded inner
ellipsoid. The natural number counts candidate checks, not machine steps. -/
namespace FlatnessBits.RoundingBits
open SystemReader FlatnessGeometry Columns

def first (xs : Bits) : Option (Bits × ℕ) := do
  let s ← SystemReader.decode xs
  let ((C,a),t) ← RoundingLoop.run s.A s.b
  some (system (innerMatrix C) a,t)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem first_system : first (system A b) =
    (RoundingLoop.run A b).map (fun z ↦ (system (innerMatrix z.1.1) z.1.2,z.2)) := by
  have e : SystemReader.decode (system A b) = some ⟨m,n,A,b⟩ := decode_encode ⟨m,n,A,b⟩
  cases h : RoundingLoop.run A b <;> simp [first,e,h]

theorem first_domain : (first (system A b)).isSome = true ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
    IsCompact (rational_matrix_polyhedron A b) := by
  rw [first_system, Option.isSome_map, RoundingLoop.run_iff]

theorem first_spec {y : Bits} {t : ℕ} (e : first (system A b) = some (y, t)) :
    ∃ (C : Shape n) (a : Fin n → ℚ),
      RoundingLoop.run A b = some ((C,a),t) ∧ IsUnit C.det ∧
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      y = system (innerMatrix C) a ∧
      SystemReader.decode y = some ⟨n,n,innerMatrix C,a⟩ := by
  rw [first_system] at e
  obtain ⟨⟨⟨C,a⟩,u⟩,h,he⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hc,hi,ho⟩ := RoundingLoop.run_sound A b h
  exact ⟨C,a,h,hc,hi,ho,rfl,decode_encode ⟨n,n,innerMatrix C,a⟩⟩

theorem canonical {xs y : Bits} {t : ℕ} (h : first xs = some (y, t)) :
    ∃ s : Input, xs = s.encode ∧
      (interior (rational_matrix_polyhedron s.A s.b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron s.A s.b) := by
  cases he : SystemReader.decode xs with
  | none => simp [first,he] at h
  | some s =>
    have e := (decode_iff xs s).mp he
    refine ⟨s,e,(first_domain s.A s.b).mp ?_⟩
    rw [e,Input.encode] at h
    rw [h]
    rfl

/-- Feed precisely the emitted bits to the existing certificate checker.
The change of coordinates is still explicit input to this checker. -/
def checked (V : ZMatrix n) (xs : Bits) : Option Bits := do
  let (ys,_) ← first xs
  let s ← SystemReader.decode ys
  if h : s.m = n ∧ s.n = n then
    Checked.run (s.A.submatrix (Fin.cast h.1.symm) (Fin.cast h.2.symm))
      (s.b ∘ Fin.cast h.1.symm) V
  else none

theorem checked_spec (V : ZMatrix n) {y : Bits} {t : ℕ}
    (h : first (system A b) = some (y, t)) :
    ∃ (C : Shape n) (a : Fin n → ℚ),
      IsUnit C.det ∧ E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      checked V (system A b) = Checked.run (innerMatrix C) a V := by
  obtain ⟨C,a,_,hc,hi,ho,_,he⟩ := first_spec A b h
  refine ⟨C,a,hc,hi,ho,?_⟩
  simp [checked,h,he]

theorem checked_sound (V : ZMatrix n) {z : Bits} (h : checked V (system A b) = some z) :
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
      (FlatDirectionCertificate (rational_matrix_polyhedron A b)), z = encodeCertificate c := by
  cases he : first (system A b) with
  | none => simp [checked,he] at h
  | some r =>
    obtain ⟨C,a,hc,hi,ho,e⟩ := checked_spec A b V he
    rw [e] at h
    obtain ⟨⟨d,hd⟩,_⟩ := Checked.run_spec _ _ _ h
    refine ⟨liftCertificate hc hi ho d,?_⟩
    rw [encodeCertificate,liftCertificate_preserves_data]
    exact hd

theorem checked_available (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (V : ZMatrix n) (z : Bits), checked V (system A b) = some z := by
  obtain ⟨⟨y,t⟩,e⟩ := Option.isSome_iff_exists.mp ((first_domain A b).mpr ⟨hi,hk⟩)
  obtain ⟨C,a,_,hc,hin,hout,_,he⟩ := first_spec A b e
  obtain ⟨V,_,hs⟩ := Checked.exists_run _ (innerMatrix_nonsingular hc)
  obtain ⟨d,hd⟩ := hs a
  refine ⟨V,encodeSharp d,?_⟩
  simpa [checked,e,he] using hd

end FlatnessBits.RoundingBits
