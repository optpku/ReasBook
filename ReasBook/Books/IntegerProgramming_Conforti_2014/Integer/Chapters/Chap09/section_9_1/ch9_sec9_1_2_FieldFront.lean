/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapEllipsoid

/-! Charge the two canonical input reads and preserve the original certificates. -/
namespace FlatnessBits.FieldFront
open SystemReader Polynomial FlatnessGeometry

def first (a : Input) (u : ℕ) : Option (Option (Bits × ℕ) × ℕ) := do
  let (ok,t) ← ReducedDomain.check a.A a.b
  if !ok then return (none,u+t)
  let (y,c,r) ← MeterRounding.solve a.A a.b
  return (some (y,c),u+t+r)

theorem shifted (a : Input) (u v : ℕ) {y : Option (Bits × ℕ)} {t : ℕ}
    (h : first a u = some (y,t)) :
    ∃ w, first a v = some (y,w) ∧ w+u = t+v := by
  cases hc : ReducedDomain.check a.A a.b with
  | none => simp [first,hc] at h
  | some z =>
    obtain ⟨b,k⟩ := z
    cases b with
    | false =>
      simp [first,hc] at h
      exact ⟨v+k,by simp [first,hc,h.1],by omega⟩
    | true =>
      cases hs : MeterRounding.solve a.A a.b with
      | none => simp [first,hc,hs] at h
      | some r =>
        obtain ⟨ys,c,l⟩ := r
        simp [first,hc,hs] at h
        exact ⟨v+k+l,by simp [first,hc,hs,h.1],by omega⟩

def read (xs : Bits) (h : FieldSystem.Encoded xs) :=
  let z := FieldSystem.decode xs h
  first z.1 z.2

theorem equal (a : Input) (h : FieldSystem.Encoded a.encode) :
    read a.encode h = first a (FieldSystem.ticks a) := by
  rw [read,(FieldSystem.certified a).1]

theorem original (a : Input) : ∃ u, MeterRounding.run a.encode = first a u := by
  obtain ⟨_,hp⟩ := CanonicalInput.encoded
  obtain ⟨u,hu,_⟩ := hp a
  refine ⟨u,?_⟩
  rw [MeterRounding.run,hu]
  rfl

theorem ready (xs : Bits) (h : FieldSystem.Encoded xs) : SwapFlatness.Ready (read xs h) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨u,hu⟩ := original a
  intro y c t e
  rw [equal] at e
  obtain ⟨w,hw,_⟩ := shifted a _ u e
  exact SwapFlatness.ready _ y c w (hu.trans hw)

def run (xs : Bits) (h : FieldSystem.Encoded xs) := SwapFlatness.complete (read xs h) (ready xs h)

theorem again {xs : Bits} (h : FieldSystem.Encoded xs) {y : Bits} {c t : ℕ}
    (e : read xs h = some (some (y,c),t)) (hy : FieldSystem.Encoded y) :
    run xs h = (SwapEllipsoid.onTape false y hy).map
      (fun z ↦ (z.1,t+(2*y.length+2)+z.2)) := by
  suffices ∀ g : SwapFlatness.Ready (read xs h),
      SwapFlatness.complete (read xs h) g = (SwapEllipsoid.onTape false y hy).map
      (fun z ↦ (z.1,t+(2*y.length+2)+z.2)) from this (ready xs h)
  rw [e]
  intro g
  simp [SwapFlatness.complete,RoutineRun.attached]
  cases SwapEllipsoid.onTape false y hy <;> rfl

theorem transfer (a : Input) {ys : Bits} {t : ℕ} (h : SwapFlatness.run a.encode = some (ys,t)) :
    ∃ w, run a.encode ⟨a,rfl⟩ = some (ys,w) ∧ w ≤ t + 14*a.encode.length := by
  have hstep : ∃ y c s, MeterRounding.run a.encode = some (some (y,c),s) := by
    suffices ∀ r (g : SwapFlatness.Ready r), SwapFlatness.complete r g = some (ys,t) →
      ∃ y c s, r = some (some (y,c),s) from this _ _ h
    rintro (_ | ⟨(_ | ⟨y,c⟩),s⟩) g e
    · contradiction
    · contradiction
    · exact ⟨_,_,_,rfl⟩
  obtain ⟨y,c,s,e⟩ := hstep
  have hy := SwapFlatness.ready _ y c s e
  obtain ⟨u,hu⟩ := original a
  obtain ⟨v,hv,he⟩ := shifted a u (FieldSystem.ticks a) (hu.symm.trans e)
  rw [SwapFlatness.finish e hy] at h
  have hm := (equal a ⟨a,rfl⟩).trans hv
  rw [again _ hm hy]
  cases ha : SwapEllipsoid.onTape false y hy with
  | none => rw [ha] at h; contradiction
  | some z =>
    obtain ⟨zs,j⟩ := z
    simp [ha] at h
    obtain ⟨rfl,rfl⟩ := h
    have := FieldSystem.linear a
    exact ⟨_,rfl,by omega⟩

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
      run (system A b) ⟨⟨m,d,A,b⟩,rfl⟩ = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,_,hp⟩ := MeterRounding.textbook d
  obtain ⟨q,hq⟩ := SwapEllipsoid.from_canonical d
  refine ⟨2*p+2+q.comp p+14*(5*X+C (2*d.size+2)),?_⟩
  intro m A b hi hk
  obtain ⟨ans,t,ht,hb,ha⟩ := hp A b
  cases ans with
  | none => exact (ha ⟨hi,hk⟩).elim
  | some r =>
    obtain ⟨y,i⟩ := r
    obtain ⟨⟨C,a,hc,hin,hout,rfl,_⟩,_⟩ := ha
    obtain ⟨c,v,hv,hl,hv'⟩ := hq _ a false (innerMatrix_nonsingular hc)
    let a₀ : Input := ⟨m,d,A,b⟩
    obtain ⟨u,hu⟩ := original a₀
    obtain ⟨w,hw,ew⟩ := shifted a₀ u (FieldSystem.ticks a₀) (hu.symm.trans ht)
    have hm := (equal a₀ ⟨a₀,rfl⟩).trans hw
    refine ⟨liftCertificate hc hin hout c,w+(2*(system (innerMatrix C) a).length+2)+v,?_,?_,?_⟩
    · rw [encodeCertificate,liftCertificate_preserves_data]
      change run a₀.encode ⟨a₀,rfl⟩ = _
      rw [again _ hm ⟨⟨d,d,innerMatrix C,a⟩,rfl⟩,hv]
      rfl
    · rw [encodeCertificate,liftCertificate_preserves_data]
      change (encodeSharp c).length < _
      omega
    · change t+(system (innerMatrix C) a).length ≤ _ at hb
      have hs : FieldSystem.ticks a₀ ≤ 14*(5*rational_linear_system_encoding_size A b + 2*d.size+2) :=
        (FieldSystem.linear a₀).trans (Nat.mul_le_mul_left _ (size_bounds A b).2)
      have hq' := hv'.trans (evalMono q ((Nat.le_add_left _ _).trans hb))
      simp only [eval_add,eval_mul,eval_X,eval_C,eval_ofNat,eval_comp]
      omega

end FlatnessBits.FieldFront

namespace FlatnessBits.FieldFront
open SystemReader
theorem balance (a : Input) {u : ℕ} (hc : CanonicalInput.decode a.encode = some (a,u)) {ys : Bits} {t : ℕ} (h : SwapFlatness.run a.encode = some (ys,t)) :
    ∃ w, run a.encode ⟨a,rfl⟩ = some (ys,w) ∧ w+u = t+FieldSystem.ticks a := by
  have hstep : ∃ y c s, MeterRounding.run a.encode = some (some (y,c),s) := by
    suffices ∀ r (g : SwapFlatness.Ready r), SwapFlatness.complete r g = some (ys,t) →
      ∃ y c s, r = some (some (y,c),s) from this _ _ h
    rintro (_ | ⟨(_ | ⟨y,c⟩),s⟩) g e
    · contradiction
    · contradiction
    · exact ⟨_,_,_,rfl⟩
  obtain ⟨y,c,s,e⟩ := hstep
  have hy := SwapFlatness.ready _ y c s e
  have hu : MeterRounding.run a.encode = first a u := by rw [MeterRounding.run,hc]; rfl
  obtain ⟨v,hv,he⟩ := shifted a u (FieldSystem.ticks a) (hu.symm.trans e)
  rw [SwapFlatness.finish e hy] at h
  have hm := (equal a ⟨a,rfl⟩).trans hv
  rw [again _ hm hy]
  cases ha : SwapEllipsoid.onTape false y hy with
  | none => rw [ha] at h; contradiction
  | some z =>
    obtain ⟨zs,j⟩ := z
    simp [ha] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,rfl,by omega⟩

end FlatnessBits.FieldFront
